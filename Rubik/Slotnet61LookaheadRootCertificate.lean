module

public import Rubik.Slotnet61LookaheadRectangles
public import Rubik.Slotnet61LookaheadPackedCounts
public import Rubik.PackedDigitsFin
public import Rubik.Slotnet61LookaheadReplay
public import Mathlib.Data.BitVec
import Mathlib.Tactic

/-! A prefix certificate consists of route words and a cover of the joint
inputs by rectangles. Its checks are independent of the route scoring rule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose PackedDigits Finset

abbrev TailLane := Fin (2 ^ 16)

noncomputable def tailLaneEquiv : CoarseTail ≃ {i : TailLane // (BitVec.ofFin i).cpop.toNat = 8} :=
  (finCongr coarseSecondSize_eq).trans ((weightOrdinal 16 8).trans
    (Equiv.subtypeEquiv BitVec.equivFin.toEquiv fun _ => Iff.rfl))

def tailLane (x : CoarseTail) : TailLane := (unrankBits 16 8 x.val).toFin

theorem tailLaneEquiv_val (x : CoarseTail) : (tailLaneEquiv x).val = tailLane x := rfl

theorem tailLane_injective : Function.Injective tailLane := by
  intro x y h
  apply tailLaneEquiv.injective
  exact Subtype.ext h

theorem tailLane_weight (x : CoarseTail) : (BitVec.ofFin (tailLane x)).cpop.toNat = 8 :=
  (tailLaneEquiv x).property

private theorem sum_tailLanes (f : TailLane → Nat) :
    (∑ i : TailLane, if (BitVec.ofFin i).cpop.toNat = 8 then f i else 0) =
      ∑ x : CoarseTail, f (tailLane x) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => tailLane a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _, tailLane_weight a⟩
  · intro a _ b _ h
    exact tailLane_injective h
  · intro i hi
    obtain ⟨x, hx⟩ := tailLaneEquiv.surjective ⟨i, (mem_filter.mp hi).2⟩
    exact ⟨x, mem_univ _, congrArg Subtype.val hx⟩

def guardLane (i : TailLane) : Nat := 32 * i.val + 31

/-- The guard fields of the weight filter, with the zero and one cases in
the lower and upper halves respectively. -/
def weightGuards : Nat → Nat → Nat
  | 0, k => if k = 0 then 2 ^ 31 else 0
  | n + 1, k => appendBitmap (32 * 2 ^ n) (weightGuards n k)
      (if k = 0 then 0 else weightGuards n (k - 1))

theorem weightGuards_bit (n k : Nat) (x : BitVec n) :
    (weightGuards n k).testBit (32 * x.toNat + 31) = decide (x.cpop.toNat = k) := by
  induction n generalizing k with
  | zero =>
    have hx : x = 0 := BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp x.isLt)
    subst x
    cases k <;> simp [weightGuards]
    decide
  | succ n ih =>
    let lo := x.setWidth n
    let bit := x.msb
    have hx : x = BitVec.cons bit lo := (BitVec.cons_msb_setWidth x).symm
    rw [hx, BitVec.toNat_cons', BitVec.toNat_cpop_cons, weightGuards]
    cases bit with
    | false =>
      simp only [Bool.toNat_false, Nat.zero_shiftLeft, Nat.zero_add]
      have h : 32 * lo.toNat + 31 < 32 * 2 ^ n := by have := lo.isLt; omega
      rw [appendBitmap_testBit_low _ _ _ _ h, ih]
    | true =>
      simp only [Bool.toNat_true, Nat.one_shiftLeft, Nat.mul_add, Nat.add_assoc]
      rw [appendBitmap_testBit_high _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      cases k <;> simp [ih, Nat.add_comm 1]

def tailGuards : Nat := weightGuards 16 8

theorem tailGuards_bit (i : TailLane) :
    tailGuards.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8) :=
  weightGuards_bit _ _ (BitVec.ofFin i)

private theorem chosenSwaps_append_eq {n : Nat} (a b : List (SwapOptions n))
    (u v : List Bool) (hlen : a.length = u.length) :
    chosenSwaps (a ++ b) (u ++ v) = chosenSwaps a u ++ chosenSwaps b v := by
  simp only [chosenSwaps, List.zipWith_append hlen, List.flatten_append]

private theorem chosenSwaps_lift_eq {n m : Nat} (emb : Fin n → Fin m)
    (stages : List (SwapOptions n)) (bs : List Bool) :
    chosenSwaps (liftSwaps emb stages) bs =
      (chosenSwaps stages bs).map (fun (a, b) => (emb a, emb b)) := by
  induction stages generalizing bs with
  | nil => cases bs <;> rfl
  | cons st stages ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [liftSwaps, chosenSwaps, List.map_cons, List.zipWith_cons_cons,
        List.flatten_cons, List.map_append]
      exact congrArg ((st b).map _ ++ ·) (ih bs)

private theorem eval_castAdd_tail {α : Type*} (s : List (Fin 8 × Fin 8))
    (q : Fin 24 → α) (i : Fin 16) :
    eval colorSwap (s.map fun (a,b) => (Fin.castAdd 16 a, Fin.castAdd 16 b)) q (Fin.natAdd 8 i) =
      q (Fin.natAdd 8 i) := by
  induction s generalizing q with
  | nil => rfl
  | cons pair s ih =>
    obtain ⟨a,b⟩ := pair
    simp only [List.map_cons, eval_cons, Equiv.Perm.mul_apply, ih]
    change q (Equiv.swap (Fin.castAdd 16 a) (Fin.castAdd 16 b) (Fin.natAdd 8 i)) = _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro h
      have hp := congrArg Fin.val h
      simp at hp
      omega
    · intro h
      have hp := congrArg Fin.val h
      simp at hp
      omega

private theorem tailSwapCheck_append (key : FirstKey) (front back : List Bool)
    (hf : front.length = 24) (swaps : List (Fin 16 × Fin 16)) :
    tailSwapCheck key (front ++ back) swaps = tailSwapCheck key front swaps := by
  have hn : refinedSplit24.length = front.length := (by decide : refinedSplit24.length = 24).trans hf.symm
  let finishStages := liftSwaps (Fin.castAdd 16) (refinedFinish 0)
  have hplain : chosenSwaps firstPacketStages front = chosenSwaps refinedSplit24 front := by
    change chosenSwaps (refinedSplit24 ++ finishStages) front = _
    simpa only [List.append_nil, chosenSwaps, List.zipWith_nil_right, List.flatten_nil]
      using chosenSwaps_append_eq refinedSplit24 finishStages front [] hn
  unfold tailSwapCheck
  rw [hplain]
  have hfull : chosenSwaps firstPacketStages (front ++ back) =
      chosenSwaps refinedSplit24 front ++ chosenSwaps finishStages back :=
    chosenSwaps_append_eq refinedSplit24 finishStages front back hn
  rw [hfull, eval_append]
  simp only [Equiv.Perm.mul_apply, finishStages, chosenSwaps_lift_eq, eval_castAdd_tail]

structure PrefixProposal where
  splitWord : Nat
  finishActs : List Nat
  swaps : List (Fin 16 × Fin 16)

def PrefixProposal.acts (r : PrefixProposal) : List Nat :=
  ((unpackWord 24 r.splitWord).map fun b => if b then 2 ^ paletteSize - 1 else 0) ++ r.finishActs

private theorem PrefixProposal.laneWord_acts (r : PrefixProposal) (j : Palette) :
    laneWord r.acts j.val = unpackWord 24 r.splitWord ++ laneWord r.finishActs j.val := by
  simp only [PrefixProposal.acts, laneWord, List.map_append, List.map_map]
  apply congrArg (· ++ _)
  conv_rhs => rw [← List.map_id (unpackWord 24 r.splitWord)]
  apply List.map_congr_left
  intro b _
  cases b <;> simp [Nat.testBit_two_pow_sub_one, j.isLt]

/-- The eight columns of the fixed seventy-palette input table. -/
def paletteColumn (i : Nat) : Nat :=
  ([39598293042102769391, 79160521449945279351, 158176784465928834491, 315632277895921496541, 624917267160977931806, 1143734126216965292000, 1180555591954752045056, 1180591620683051565056] : List Nat)[i]?.getD 0

def palettePlane (flag : Fin 3 → Bool) (i : Nat) : Nat :=
  let full := 2 ^ paletteSize - 1
  match flag 0, flag 1 with
  | true, true => full
  | true, false => paletteColumn i
  | false, true => full ^^^ paletteColumn i
  | false, false => 0

private theorem palettePlane_eq (flag : Fin 3 → Bool) (i : Fin 8) :
    palettePlane flag i.val = (pack fun j : Palette =>
      if (paletteMask j.val).getLsbD i.val then flag 0 else flag 1).toNat := by
  have h : ∀ (a b : Bool) (i : Fin 8), palettePlane (fun x => if x.val = 0 then a else b) i.val =
    (pack fun j : Palette => if (paletteMask j.val).getLsbD i.val then a else b).toNat := by
    decide +kernel
  have hflag : palettePlane flag i.val =
      palettePlane (fun x => if x.val = 0 then flag 0 else flag 1) i.val := by
    simp [palettePlane]
  rw [hflag, h]

/-- Use the multiplicative binomial formula when constructing a mask to replay. -/
def fastMaskUnrank : (n k : Nat) → Fin (n.choose k) → Mask n k
  | 0, 0, _ => .zero
  | 0, k + 1, i => Fin.elim0 i
  | n + 1, 0, _ => .skip (fastMaskUnrank n 0 ⟨0, by simp⟩)
  | n + 1, k + 1, i =>
    if h : i.val < Nat.fast_choose n (k + 1) then
      .skip (fastMaskUnrank n (k + 1) ⟨i.val, by simpa only [← Nat.choose_eq_fast_choose] using h⟩)
    else
      .take (fastMaskUnrank n k ⟨i.val - Nat.fast_choose n (k + 1), by
        have hi := i.isLt
        have hpas := Nat.choose_succ_succ' n k
        rw [← Nat.choose_eq_fast_choose] at h ⊢
        omega⟩)

theorem fastMaskUnrank_eq (n k : Nat) (i : Fin (n.choose k)) :
    fastMaskUnrank n k i = unrank n k i := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k
    · simp only [fastMaskUnrank, unrank, ih]
    · simp only [fastMaskUnrank, unrank, ← Nat.choose_eq_fast_choose, ih]

def fastFirstMask (x : FirstMask) : Mask 24 8 :=
  fastMaskUnrank 24 8 (x.cast firstPacketSize_eq)

theorem fastFirstMask_eq (x : FirstMask) : fastFirstMask x = firstMaskAt x :=
  fastMaskUnrank_eq _ _ _

def cachedInputWireNumber (x : FirstMask) : Fin 24 → Nat :=
  (fastFirstMask x).scatter id (8 + ·)

theorem cachedInputWireNumber_eq (x : FirstMask) :
    cachedInputWireNumber x = inputWireNumber x := by
  simp only [cachedInputWireNumber, fastFirstMask_eq, inputWireNumber]

def cachedFirstPaletteInput (x : FirstMask) (flag : Fin 3 → Bool) : Nat :=
  encodePlanes paletteSize ((fastFirstMask x).scatter (palettePlane flag)
    (fun _ => if flag 2 then 2 ^ paletteSize - 1 else 0))

private theorem cachedFirstPaletteInput_eq (x : FirstMask) (flag : Fin 3 → Bool) :
    cachedFirstPaletteInput x flag = firstPaletteInput x flag := by
  unfold cachedFirstPaletteInput firstPaletteInput
  rw [fastFirstMask_eq]
  apply congrArg (encodePlanes paletteSize)
  funext i
  have hl := (firstMaskAt x).groupIndex_lt i
  generalize he : (firstMaskAt x).groupIndex i = q at hl
  obtain ⟨left, j⟩ := q
  cases left
  · simp [Mask.scatter, he]
  · simp only [ite_true] at hl
    simpa only [Mask.scatter, he, Bool.true_eq, ite_true] using palettePlane_eq flag ⟨j, hl⟩


def cachedFirstPaletteCheck (x : FirstMask) (acts : List Nat) : Bool :=
  packetCheck firstPacketStages paletteSize firstFlags (cachedFirstPaletteInput x) firstPacketTarget acts

theorem cachedFirstPaletteCheck_eq (x : FirstMask) (acts : List Nat) :
    cachedFirstPaletteCheck x acts = firstPaletteCheck x acts := by
  unfold cachedFirstPaletteCheck firstPaletteCheck
  rw [show cachedFirstPaletteInput x = firstPaletteInput x from funext (cachedFirstPaletteInput_eq x)]

/-- Replay all wire labels at once in five-bit fields. -/
def packedTailSwapCheck (x : FirstMask) (word : List Bool) (swaps : List (Fin 16 × Fin 16)) : Bool :=
  let labeled := encodePlanes 5 (cachedInputWireNumber x)
  let output := playBlocks 5 (chosenSwaps firstPacketStages word) labeled
  let reference := playBlocks 5 swaps (encodePlanes 5 (n := 16) (fun i => 8 + i.val))
  (output >>> 40) == reference

theorem packedTailSwapCheck_sound (x : FirstMask) (word : List Bool)
    (swaps : List (Fin 16 × Fin 16)) (h : packedTailSwapCheck x word swaps = true) :
    tailSwapCheck (⟨0, by decide⟩, x) word swaps = true := by
  simp only [packedTailSwapCheck, cachedInputWireNumber_eq] at h
  apply List.all_eq_true.mpr
  intro i _
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 5
  · have ho := congrFun (readLane_playBlocks hb (chosenSwaps firstPacketStages word)
      (encodePlanes 5 (inputWireNumber x))) (Fin.natAdd 8 i)
    have hr := congrFun (readLane_playBlocks hb swaps
      (encodePlanes 5 (n := 16) (fun j => 8 + j.val))) i
    rw [readLane_encodePlanes hb, colorSwap_word] at ho hr
    rw [colorSwap_word, colorSwap_word]
    change (playBlocks 5 (chosenSwaps firstPacketStages word) (encodePlanes 5 (inputWireNumber x))).testBit
      ((Fin.natAdd 8 i).val * 5 + b) = _ at ho
    change (playBlocks 5 swaps (encodePlanes 5 (n := 16) (fun j => 8 + j.val))).testBit
      (i.val * 5 + b) = _ at hr
    simp only [Function.comp_apply] at ho hr ⊢
    rw [← ho, ← hr]
    have he := congrArg (fun v : Nat => v.testBit (i.val * 5 + b)) (beq_iff_eq.mp h)
    simp only [Nat.testBit_shiftRight] at he
    rw [Fin.val_natAdd, show (8 + i.val) * 5 + b = 40 + (i.val * 5 + b) by omega]
    exact he
  · rw [colorSwap_word, colorSwap_word]
    simp only [Function.comp_apply, inputWireNumber_eq]
    have hl : 24 ≤ 2 ^ b := by
      exact (by decide : 24 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _) hl),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 8 + ((wirePermutation swaps).symm i).val < 24 by
        have := ((wirePermutation swaps).symm i).isLt
        omega) hl)]

def PrefixProposal.check (x : FirstMask) (r : PrefixProposal) : Bool :=
  cachedFirstPaletteCheck x r.acts &&
    packedTailSwapCheck x (unpackWord 24 r.splitWord) r.swaps

def PrefixProposal.route (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (j : Palette) : FirstRoute (j, x) :=
  FirstRoute.ofPalettePacket x r.acts
    ((cachedFirstPaletteCheck_eq x r.acts).symm.trans (Bool.and_eq_true_iff.mp h).1) j

theorem PrefixProposal.route_tail (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (j : Palette) (k : CoarseTail) :
    tailLane (tailOrdinal ((r.route x h j).remaining (tailReference k))) =
      (eval bitSwap r.swaps (BitVec.ofFin (tailLane k))).toFin := by
  have checked : tailSwapCheck (j, x) (laneWord r.acts j.val) r.swaps = true := by
    rw [r.laneWord_acts, tailSwapCheck_append]
    · exact packedTailSwapCheck_sound x _ _ (Bool.and_eq_true_iff.mp h).2
    · simp [unpackWord]
  have had := (r.route x h j).tailSwapCheck_action r.swaps checked (tailReference k)
  let u := (r.route x h j).remaining (tailReference k)
  obtain ⟨⟨y, a⟩, hy⟩ := tailDomain.surjective u
  have hy' : tailOrdinal u = y := by rw [← hy, tailOrdinal, tailDomain.symm_apply_apply]
  have hp := tailDomain_pack y a
  rw [hy] at hp
  change pack (secondFlag ∘ u.val) = BitVec.ofFin (tailLane y) at hp
  rw [hy']
  apply congrArg BitVec.toFin
  change BitVec.ofFin (tailLane y) = _
  rw [← hp]
  change pack (secondFlag ∘ ((r.route x h j).remaining (tailReference k)).val) = _
  rw [had, packing_commutes]
  exact congrArg (fun b : BitVec 16 => eval bitSwap r.swaps b) (tailDomain_pack k _)

theorem eval_bitSwap_reverse {n : Nat} (s : List (Fin n × Fin n)) :
    eval bitSwap s.reverse = (eval bitSwap s)⁻¹ := by
  simpa [undo] using (eval_undo bitSwap id (fun _ => rfl) s)

noncomputable def PrefixProposal.tailEquiv (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) : CoarseTail ≃ CoarseTail :=
  Equiv.ofBijective (fun k => tailOrdinal
    ((r.route x h ⟨0, by decide⟩).remaining (tailReference k)))
    ((Finite.injective_iff_bijective).mp fun a b hab => by
      apply tailLane_injective
      have hp := congrArg tailLane hab
      rw [r.route_tail, r.route_tail] at hp
      exact congrArg BitVec.toFin ((eval bitSwap r.swaps).injective (BitVec.eq_of_toNat_eq (congrArg Fin.val hp))))

theorem PrefixProposal.tailEquiv_apply_lane (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (k : CoarseTail) :
    tailLane (r.tailEquiv x h k) = (eval bitSwap r.swaps (BitVec.ofFin (tailLane k))).toFin :=
  r.route_tail x h _ k

theorem PrefixProposal.tailEquiv_symm_apply_lane (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (k : CoarseTail) :
    tailLane ((r.tailEquiv x h).symm k) =
      (eval bitSwap r.swaps.reverse (BitVec.ofFin (tailLane k))).toFin := by
  rw [eval_bitSwap_reverse]
  have he := r.tailEquiv_apply_lane x h ((r.tailEquiv x h).symm k)
  rw [(r.tailEquiv x h).apply_symm_apply] at he
  have hf := congrArg (fun i : TailLane => ((eval bitSwap r.swaps).symm (BitVec.ofFin i)).toFin) he
  change _ = ((eval bitSwap r.swaps).symm ((eval bitSwap r.swaps) _)).toFin at hf
  rw [Equiv.symm_apply_apply] at hf
  exact hf.symm

abbrev ProposalIndex := Fin 8

def classMask (classify : Palette → Palette) (g : Palette) : Nat :=
  (pack fun j : Palette => classify j == g).toNat

theorem classMask_bit (classify : Palette → Palette) (g j : Palette) :
    (classMask classify g).testBit j.val = (classify j == g) := by
  rw [classMask, BitVec.testBit_toNat, getLsbD_pack]

structure PrefixRoot where
  proposal : ProposalIndex → PrefixProposal
  classify : Palette → Palette
  paletteMask : Palette → Nat
  paletteMask_bit : ∀ g j, (paletteMask g).testBit j.val = (classify j == g)
  votes : Palette → ProposalIndex → Nat

def PrefixRoot.marked (p : PrefixRoot) (g : Palette) (r : ProposalIndex) (h : CoarseTail) : Bool :=
  (p.votes g r).testBit (guardLane (tailLane h))

def PrefixRoot.union (p : PrefixRoot) (g : Palette) : Nat :=
  (List.finRange 8).foldl (fun a r => a ||| p.votes g r) 0

private theorem union_bit (p : PrefixRoot) (g : Palette) (i : Nat) :
    (p.union g).testBit i = (List.finRange 8).any (fun r => (p.votes g r).testBit i) := by
  unfold PrefixRoot.union
  suffices ∀ (rs : List ProposalIndex) (a : Nat),
      (rs.foldl (fun b r => b ||| p.votes g r) a).testBit i =
        (a.testBit i || rs.any (fun r => (p.votes g r).testBit i)) by
    simp [this]
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih => intro a; simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]

def PrefixProposal.checkWithInput (r : PrefixProposal) (marked first labels : Nat) : Bool :=
  let acts := r.acts
  (((acts.length == firstPacketStages.length) &&
    (runPackedStrict paletteSize firstPacketStages acts marked ==
      targetPlanes paletteSize ((fun i => i < 2) ∘ firstPacketTarget)) &&
    (runPackedStrict paletteSize firstPacketStages acts first ==
      targetPlanes paletteSize ((fun i => i == 0) ∘ firstPacketTarget))) &&
    ((playBlocksStrict 5 (chosenSwaps firstPacketStages (unpackWord 24 r.splitWord)) labels >>> 40) ==
      playBlocksStrict 5 r.swaps (encodePlanes 5 (n := 16) (fun i => 8 + i.val))))

theorem PrefixProposal.checkWithInput_eq (r : PrefixProposal) (x : FirstMask) :
    r.checkWithInput (cachedFirstPaletteInput x (· < 2)) (cachedFirstPaletteInput x (· == 0))
      (encodePlanes 5 (cachedInputWireNumber x)) = r.check x := by
  simp only [PrefixProposal.checkWithInput, PrefixProposal.check, runPackedStrict_eq,
    playBlocksStrict_eq, cachedFirstPaletteCheck, packetCheck, firstFlags, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc, packedTailSwapCheck]

/-- Share the input planes among the candidate routes of this root. -/
def PrefixRoot.geometryCheck (p : PrefixRoot) (x : FirstMask) : Bool :=
  forceNat (cachedFirstPaletteInput x (· < 2)) fun marked =>
  forceNat (cachedFirstPaletteInput x (· == 0)) fun first =>
  forceNat (encodePlanes 5 (cachedInputWireNumber x)) fun labels =>
    (List.finRange 8).all fun r => (p.proposal r).checkWithInput marked first labels

theorem PrefixRoot.geometryCheck_eq (p : PrefixRoot) (x : FirstMask) :
    p.geometryCheck x = ((List.finRange 8).all fun r => (p.proposal r).check x) := by
  simp only [PrefixRoot.geometryCheck, forceNat_eq, PrefixProposal.checkWithInput_eq]

def PrefixRoot.check (p : PrefixRoot) (x : FirstMask) (valid : Nat) : Bool :=
  p.geometryCheck x && (List.finRange paletteSize).all fun g =>
    p.paletteMask g == 0 || p.union g &&& valid == valid

theorem PrefixRoot.proposal_ok (p : PrefixRoot) (x : FirstMask) {valid : Nat}
    (h : p.check x valid = true) (r : ProposalIndex) : (p.proposal r).check x = true :=
  List.all_eq_true.mp ((p.geometryCheck_eq x).symm.trans (Bool.and_eq_true_iff.mp h).1)
    r (List.mem_finRange r)

theorem PrefixRoot.cover (p : PrefixRoot) (x : FirstMask) {valid : Nat}
    (hv : ∀ k, valid.testBit (guardLane (tailLane k)) = true) (h : p.check x valid = true)
    (j : Palette) (k : CoarseTail) :
    ∃ r, p.marked (p.classify j) r k = true := by
  let g := p.classify j
  have hn : p.paletteMask g ≠ 0 := by
    intro hz
    have hm := p.paletteMask_bit g j
    rw [hz, Nat.zero_testBit] at hm
    simp [g] at hm
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 g (List.mem_finRange g)
  have he : p.union g &&& valid = valid := by simpa [hn] using hc
  have hb := congrArg (fun n : Nat => n.testBit (guardLane (tailLane k))) he
  simp only [Nat.testBit_and, hv, Bool.and_true, union_bit, List.any_eq_true] at hb
  obtain ⟨r, _, hr⟩ := hb
  exact ⟨r, hr⟩

noncomputable def prefixPolicy (roots : FirstMask → PrefixRoot) (valid : Nat)
    (hv : ∀ k, valid.testBit (guardLane (tailLane k)) = true)
    (checks : ∀ x, (roots x).check x valid = true)
    (second : Palette → List Nat) (hs : ∀ j, secondPacketCheck j.val (second j) = true) :
    RectangularPolicy ProposalIndex Palette where
  classify x := (roots x).classify
  selected x := (roots x).marked
  pick k := ((roots k.1.2).cover k.1.2 hv (checks k.1.2) k.1.1 k.2).choose
  pick_ok k := ((roots k.1.2).cover k.1.2 hv (checks k.1.2) k.1.1 k.2).choose_spec
  route k r := ((roots k.2).proposal r).route k.2 ((roots k.2).proposal_ok k.2 (checks k.2) r) k.1
  output x r := ((roots x).proposal r).tailEquiv x ((roots x).proposal_ok x (checks x) r)
  output_ok k r := by
    let proposal := (roots k.1.2).proposal r
    have hp := (roots k.1.2).proposal_ok k.1.2 (checks k.1.2) r
    apply tailLane_injective
    exact (proposal.route_tail k.1.2 hp k.1.1 k.2).trans
      (proposal.tailEquiv_apply_lane k.1.2 hp k.2).symm
  second := second
  second_ok := hs

private theorem sum_finRange {A : Type*} [AddCommMonoid A] {n : Nat} (f : Fin n → A) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

def PrefixRoot.paletteCount (p : PrefixRoot) (g : Palette) : Nat :=
  packetBranchCount paletteSize (p.paletteMask g) false

theorem PrefixRoot.paletteCount_eq (p : PrefixRoot) (g : Palette) :
    p.paletteCount g = (univ.filter fun j => p.classify j = g).card := by
  rw [PrefixRoot.paletteCount, packetBranchCount_eq (by decide)]
  simp only [Bool.xor_false, p.paletteMask_bit, beq_iff_eq]

theorem PrefixRoot.paletteCount_sum (p : PrefixRoot) :
    ∑ g : Palette, p.paletteCount g = paletteSize := by
  simp only [p.paletteCount_eq, card_filter]
  rw [sum_comm]
  simp

def PrefixRoot.hits (p : PrefixRoot) (valid : Nat) (g : Palette) (r : ProposalIndex) : Nat :=
  p.votes g r &&& valid &&& spreadRows 32 (2 ^ 16) (2 ^ 31)

def PrefixRoot.hitCount (p : PrefixRoot) (valid : Nat) (g : Palette) (r : ProposalIndex) : Nat :=
  guardCount (p.hits valid g r)

private theorem PrefixRoot.hits_bit32 (p : PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (g : Palette) (r : ProposalIndex) (i : TailLane) :
    (p.votes g r &&& valid).testBit (guardLane i) =
      if (BitVec.ofFin i).cpop.toNat = 8 then (p.votes g r).testBit (guardLane i) else false := by
  rw [Nat.testBit_and, hv]
  split <;> simp_all

theorem PrefixRoot.hitCount_eq (p : PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (g : Palette) (r : ProposalIndex) :
    p.hitCount valid g r = (univ.filter fun h => p.marked g r h).card := by
  rw [PrefixRoot.hitCount, PrefixRoot.hits, guardCount_masked _ _ (by decide)]
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  change ((List.finRange (2 ^ 16)).filter
    (fun i => (p.votes g r &&& valid).testBit (guardLane i))).length = _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 ^ 16)).filter _),
    List.toFinset_filter, List.toFinset_finRange, card_filter, card_filter]
  simp only [p.hits_bit32 valid hv]
  let f (i : TailLane) := if (p.votes g r).testBit (guardLane i) then 1 else 0
  have he : (∑ i : TailLane,
      if (if (BitVec.ofFin i).cpop.toNat = 8 then (p.votes g r).testBit (guardLane i) else false)
        then 1 else 0) =
      ∑ i : TailLane, if (BitVec.ofFin i).cpop.toNat = 8 then f i else 0 := by
    apply sum_congr rfl
    intro i _
    by_cases hh : (BitVec.ofFin i).cpop.toNat = 8 <;> simp [hh, f]
  exact he.trans (sum_tailLanes f)

def PrefixRoot.firstCount (p : PrefixRoot) (valid stage : Nat) (complement : Bool) : Nat :=
  ((List.finRange 8).map fun r =>
    let bits := ((p.proposal r).acts[stage]?.getD 0) ^^^
      (if complement then 2 ^ paletteSize - 1 else 0)
    ((List.finRange paletteSize).map fun g =>
      let palettes := p.paletteMask g
      if palettes == 0 then 0 else
        packetBranchCount paletteSize (palettes &&& bits) false * p.hitCount valid g r).sum).sum

private theorem PrefixRoot.rectBranchCount (p : PrefixRoot)
    (r : ProposalIndex) (g : Palette) (stage : Nat) (complement : Bool) :
    packetBranchCount paletteSize
      (p.paletteMask g &&& (((p.proposal r).acts[stage]?.getD 0) ^^^
        (if complement then 2 ^ paletteSize - 1 else 0))) false =
    ((univ.filter fun j : Palette =>
      ((laneWord (p.proposal r).acts j.val)[stage]?.getD false) ^^ complement).filter
        fun j => p.classify j = g).card := by
  rw [packetBranchCount_eq (by decide)]
  congr 1
  ext j
  have hj : j.val < paletteSize := j.isLt
  simp only [mem_filter, mem_univ, true_and, Nat.testBit_and, Nat.testBit_xor,
    p.paletteMask_bit, Bool.xor_false, Bool.and_eq_true, beq_iff_eq, laneWord, List.getElem?_map]
  cases hs : (p.proposal r).acts[stage]? <;> cases complement <;>
    simp [Nat.testBit_two_pow_sub_one, hj, and_comm]

theorem prefixPolicy_first_rectangle (roots : FirstMask → PrefixRoot)
    (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (checks : ∀ x, (roots x).check x valid = true)
    (second : Palette → List Nat) (hs : ∀ j, secondPacketCheck j.val (second j) = true)
    (stage : Nat) (complement : Bool) :
    let p := prefixPolicy roots valid (fun k => by rw [hv, tailLane_weight]; decide) checks second hs
    (∑ r, (univ.filter fun k => p.cover.marked r k &&
      ((p.cover.route k r).firstWord[stage]?.getD false ^^ complement)).card) =
      ∑ x : FirstMask, (roots x).firstCount valid stage complement := by
  dsimp only
  simp_rw [RectangularPolicy.first_rectangle_count]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [PrefixRoot.firstCount, sum_finRange]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro g _
  let p := roots x
  change ((univ.filter fun j : Palette =>
      ((laneWord (p.proposal r).acts j.val)[stage]?.getD false) ^^ complement).filter
      fun j => p.classify j = g).card *
        (univ.filter fun h => p.marked g r h).card = _
  rw [← p.rectBranchCount r g stage complement, ← p.hitCount_eq valid hv g r]
  by_cases he : (roots x).paletteMask g = 0
  · simp only [p, he, beq_self_eq_true, ↓reduceIte, Nat.zero_and]
    rw [show packetBranchCount paletteSize 0 false = 0 by decide, Nat.zero_mul]
  · have he' : ((roots x).paletteMask g == 0) = false := by simp [he]
    simp [he', p]

private def PrefixRoot.inputWeight (p : PrefixRoot) (r : ProposalIndex) (i : TailLane) : Nat :=
  ∑ g : Palette, p.paletteCount g * (if (BitVec.ofFin i).cpop.toNat = 8 then
    ((p.votes g r).testBit (guardLane i)).toNat else 0)

private theorem PrefixRoot.inputWeight_le (p : PrefixRoot) (r : ProposalIndex) (i : TailLane) :
    p.inputWeight r i ≤ paletteSize := by
  rw [← p.paletteCount_sum]
  apply sum_le_sum
  intro g _
  calc
    _ ≤ p.paletteCount g * 1 := by
      apply Nat.mul_le_mul_left
      split
      · cases (p.votes g r).testBit (guardLane i) <;> decide
      · decide
    _ = _ := Nat.mul_one _

def PrefixRoot.tailHistogram (p : PrefixRoot) (valid : Nat) : Nat :=
  ((List.finRange 8).map fun r =>
    permuteFields 5 (p.proposal r).swaps.reverse
      (((List.finRange paletteSize).map fun g =>
        let count := p.paletteCount g
        if count == 0 then 0 else count * (p.hits valid g r >>> 31)).sum)).sum

private def PrefixRoot.outputWeight (p : PrefixRoot) (i : TailLane) : Nat :=
  ∑ r : ProposalIndex, p.inputWeight r
    ((eval bitSwap (p.proposal r).swaps.reverse) (BitVec.ofFin i)).toFin

private theorem PrefixRoot.outputWeight_le (p : PrefixRoot) (i : TailLane) :
    p.outputWeight i ≤ 8 * paletteSize := by
  unfold PrefixRoot.outputWeight
  exact (sum_le_sum (fun r _ => p.inputWeight_le r _)).trans_eq (by simp)

private theorem PrefixRoot.tailHistogram_eq (p : PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8)) :
    p.tailHistogram valid = encodeFin 32 p.outputWeight := by
  rw [PrefixRoot.tailHistogram, sum_finRange]
  change _ = encodeFin 32 (fun i : TailLane => ∑ r : ProposalIndex, p.inputWeight r
    ((eval bitSwap (p.proposal r).swaps.reverse) (BitVec.ofFin i)).toFin)
  rw [encodeFin_sum]
  apply sum_congr rfl
  intro r _
  rw [sum_finRange]
  have hh : (∑ g : Palette, if p.paletteCount g == 0 then 0 else
      p.paletteCount g * (p.hits valid g r >>> 31)) = encodeFin 32 (p.inputWeight r) := by
    change _ = encodeFin 32 (fun i : TailLane => ∑ g : Palette, p.paletteCount g *
      (if (BitVec.ofFin i).cpop.toNat = 8 then ((p.votes g r).testBit (guardLane i)).toNat else 0))
    rw [encodeFin_sum]
    apply sum_congr rfl
    intro g _
    rw [encodeFin_mul]
    by_cases he : p.paletteCount g = 0
    · simp [he]
    · simp only [beq_iff_eq, ite_eq_right he]
      apply congrArg (fun a : Nat => p.paletteCount g * a)
      rw [PrefixRoot.hits, show 32 = 31 + 1 from rfl, encodeFin_drop_guard]
      apply congrArg (encodeFin 32)
      funext i
      change ((p.votes g r &&& valid).testBit (guardLane i)).toNat = _
      rw [p.hits_bit32 valid hv]
      split <;> rfl
  rw [hh]
  exact permuteFields_encodeFin 5 _ _ (fun i => (p.inputWeight_le r i).trans_lt (by decide))

def prefixHistogram (roots : FirstMask → PrefixRoot) (valid : Nat) : Nat :=
  ((List.finRange firstPacketSize).map fun x => (roots x).tailHistogram valid).sum

private theorem prefixHistogram_digit (roots : FirstMask → PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (i : TailLane) :
    digit 32 i.val (prefixHistogram roots valid) = ∑ x : FirstMask, (roots x).outputWeight i := by
  rw [prefixHistogram, sum_finRange]
  simp_rw [PrefixRoot.tailHistogram_eq _ _ hv]
  rw [← encodeFin_sum, digit_encodeFin]
  intro j
  calc
    _ ≤ ∑ _x : FirstMask, 8 * paletteSize := sum_le_sum (fun x _ => (roots x).outputWeight_le j)
    _ < 2 ^ 32 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; decide

set_option maxRecDepth 4096 in
theorem prefixPolicy_tail_rectangle (roots : FirstMask → PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (checks : ∀ x, (roots x).check x valid = true)
    (second : Palette → List Nat) (hs : ∀ j, secondPacketCheck j.val (second j) = true)
    (stage : Nat) (complement : Bool) :
    let p := prefixPolicy roots valid (fun k => by rw [hv, tailLane_weight]; decide) checks second hs
    (∑ r, ∑ k, if p.cover.marked r k then
        p.cover.table.tailCount stage complement (p.cover.nextMask r k) else 0) =
      ∑ h : CoarseTail, digit 32 (tailLane h).val (prefixHistogram roots valid) *
        p.cover.table.tailCount stage complement h := by
  dsimp only
  simp_rw [RectangularPolicy.tail_rectangle_count]
  rw [sum_comm]
  simp_rw [prefixHistogram_digit roots valid hv, sum_mul]
  rw [sum_comm (s := (univ : Finset CoarseTail)) (t := (univ : Finset FirstMask))]
  apply sum_congr rfl
  intro x _
  simp only [PrefixRoot.outputWeight, sum_mul]
  rw [sum_comm (s := (univ : Finset CoarseTail)) (t := (univ : Finset ProposalIndex))]
  apply sum_congr rfl
  intro r _
  let prop := (roots x).proposal r
  let eqv := prop.tailEquiv x ((roots x).proposal_ok x (checks x) r)
  let count := (prefixPolicy roots valid (fun k => by rw [hv, tailLane_weight]; decide)
    checks second hs).cover.table.tailCount stage complement
  have reindex (g : Palette) :
      (∑ h : CoarseTail, if (roots x).marked g r h then count (eqv h) else 0) =
        ∑ h : CoarseTail, if (roots x).marked g r (eqv.symm h) then count h else 0 := by
    exact Fintype.sum_equiv eqv _ _ (fun h => by rw [eqv.symm_apply_apply])
  change (∑ g : Palette, (univ.filter fun j => (roots x).classify j = g).card *
      (∑ h : CoarseTail, if (roots x).marked g r h then count (eqv h) else 0)) = _
  simp_rw [reindex, ← PrefixRoot.paletteCount_eq, mul_sum]
  rw [sum_comm (s := (univ : Finset Palette)) (t := (univ : Finset CoarseTail))]
  apply sum_congr rfl
  intro h _
  rw [PrefixRoot.inputWeight, sum_mul]
  apply sum_congr rfl
  intro g _
  rw [← prop.tailEquiv_symm_apply_lane x ((roots x).proposal_ok x (checks x) r) h]
  rw [tailLane_weight]
  simp only [↓reduceIte, PrefixRoot.marked]
  let mark := ((roots x).votes g r).testBit (guardLane (tailLane (eqv.symm h)))
  change (roots x).paletteCount g * (if mark then count h else 0) =
    (roots x).paletteCount g * mark.toNat * count h
  cases mark <;> simp [Bool.toNat]

abbrev PrefixStage := Fin 25

def prefixComplement (i : PrefixStage) : Bool :=
  (jointParameters (i.castLE (by decide : 25 ≤ 61))).complement

def PrefixProposal.splitBranchVector (q : PrefixProposal) : Nat :=
  encode 64 ((List.finRange 24).map fun j =>
    (q.splitWord.testBit j.val ^^ prefixComplement j.castSucc).toNat)

def PrefixProposal.finisherBranchCount (q : PrefixProposal) (palettes : Nat) : Nat :=
  let bits := q.finishActs[0]?.getD 0 ^^^ (if prefixComplement 24 then 2 ^ paletteSize - 1 else 0)
  packetBranchCount paletteSize (palettes &&& bits) false

private theorem encode_append (width : Nat) (a b : List Nat) :
    encode width (a ++ b) = encode width a + (2 ^ width) ^ a.length * encode width b := by
  induction a with
  | nil => simp [encode]
  | cons x a ih =>
    simp only [List.cons_append, encode, List.length_cons, ih, pow_succ]
    ring

private theorem PrefixProposal.branchVector_eq (q : PrefixProposal) (palettes : Nat) :
    packetBranchCount paletteSize palettes false * q.splitBranchVector +
      (2 ^ 64) ^ 24 * q.finisherBranchCount palettes =
        encode 64 ((List.finRange 25).map fun i =>
          let bits := (q.acts[i.val]?.getD 0) ^^^
            (if prefixComplement i then 2 ^ paletteSize - 1 else 0)
          packetBranchCount paletteSize (palettes &&& bits) false) := by
  rw [show List.finRange 25 = (List.finRange 24).map Fin.castSucc ++ [Fin.last 24] from
    List.finRange_succ_last]
  simp only [List.map_append, List.map_map, List.length_map, List.length_finRange, encode_append]
  apply congrArg₂ Nat.add
  · rw [PrefixProposal.splitBranchVector, ← encode_mul, List.map_map]
    apply congrArg (encode 64)
    apply List.map_congr_left
    intro i _
    have hi : i.val < 24 := i.isLt
    have hl : i.val < ((unpackWord 24 q.splitWord).map
        fun b => if b then 2 ^ paletteSize - 1 else 0).length := by
      simp [unpackWord_length]
    simp only [Function.comp_apply, Fin.val_castSucc, PrefixProposal.acts]
    rw [List.getElem?_append_left hl]
    simp only [unpackWord, List.map_map, List.getElem?_map, List.getElem?_range, hi,
      Option.map_some, Option.getD_some, Function.comp_apply]
    rw [packetBranchCount_eq (by decide)]
    rw [packetBranchCount_eq (by decide)]
    cases hw : q.splitWord.testBit i.val <;> cases hc : prefixComplement i.castSucc <;> simp
  · apply congrArg (fun n => (2 ^ 64) ^ 24 * n)
    have hl : ((unpackWord 24 q.splitWord).map
        fun b => if b then 2 ^ paletteSize - 1 else 0).length = 24 := by simp [unpackWord_length]
    simp only [List.map_cons, List.map_nil, encode, Nat.mul_zero, Nat.add_zero,
      PrefixProposal.finisherBranchCount, PrefixProposal.acts, Fin.val_last]
    rw [List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]
    rfl

/-- Only the first finisher step has an active frequency constraint. Factor
out the twenty-four splitter digits, which are shared by all palette groups. -/
def PrefixRoot.firstVector (p : PrefixRoot) (valid : Nat) : Nat :=
  ((List.finRange 8).map fun r =>
    let q := p.proposal r
    forceNat q.splitBranchVector fun split =>
    ((List.finRange paletteSize).map fun g =>
      let palettes := p.paletteMask g
      if palettes == 0 then 0 else
        p.hitCount valid g r * (p.paletteCount g * split + (2 ^ 64) ^ 24 * q.finisherBranchCount palettes)).sum).sum

private theorem PrefixRoot.firstVector_eq (p : PrefixRoot) (valid : Nat) :
    p.firstVector valid = encodeFin 64 (fun i : PrefixStage => p.firstCount valid i.val (prefixComplement i)) := by
  unfold PrefixRoot.firstVector
  simp only [PrefixRoot.firstCount, sum_finRange, encodeFin_sum, forceNat_eq]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro g _
  by_cases hz : p.paletteMask g = 0
  · simp [hz, encodeFin_zero]
  · simp only [beq_iff_eq, ite_eq_right hz, PrefixRoot.paletteCount, PrefixProposal.branchVector_eq,
      List.ofFn_eq_map, encodeFin, ← encode_mul, List.map_map]
    apply congrArg (encode 64)
    apply List.map_congr_left
    intro i _
    exact Nat.mul_comm _ _

def prefixFirstVector (roots : FirstMask → PrefixRoot) (valid : Nat) : Nat :=
  ((List.finRange firstPacketSize).map fun x => (roots x).firstVector valid).sum

private theorem firstCount_bound (p : PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (stage : Nat) (complement : Bool) :
    p.firstCount valid stage complement ≤ 8 * paletteSize * paletteSize * coarseSecondSize := by
  simp only [PrefixRoot.firstCount, sum_finRange]
  have hr (r : ProposalIndex) (g : Palette) :
      (if p.paletteMask g == 0 then 0 else packetBranchCount paletteSize
        (p.paletteMask g &&& (((p.proposal r).acts[stage]?.getD 0) ^^^
          (if complement then 2 ^ paletteSize - 1 else 0))) false * p.hitCount valid g r)
      ≤ paletteSize * coarseSecondSize := by
    split
    · exact Nat.zero_le _
    · rw [p.rectBranchCount, p.hitCount_eq valid hv]
      apply Nat.mul_le_mul
      · have hh : (Fintype.card Palette) = paletteSize := Fintype.card_fin _
        exact (card_le_univ _).trans_eq hh
      · have hh : (Fintype.card CoarseTail) = coarseSecondSize := Fintype.card_fin _
        exact (card_le_univ _).trans_eq hh
  calc
    _ ≤ ∑ (_ : ProposalIndex), ∑ _g : Palette, paletteSize * coarseSecondSize :=
      sum_le_sum fun r _ => sum_le_sum fun g _ => hr r g
    _ = _ := by simp [mul_assoc]

theorem prefixFirstVector_digit (roots : FirstMask → PrefixRoot) (valid : Nat)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (i : PrefixStage) :
    digit 64 i.val (prefixFirstVector roots valid) =
      ∑ x : FirstMask, (roots x).firstCount valid i.val (prefixComplement i) := by
  rw [prefixFirstVector, sum_finRange]
  simp_rw [PrefixRoot.firstVector_eq]
  rw [← encodeFin_sum, digit_encodeFin]
  intro j
  calc
    _ ≤ ∑ _x : FirstMask, 8 * paletteSize * paletteSize * coarseSecondSize :=
      sum_le_sum (fun x _ => firstCount_bound (roots x) valid hv _ _)
    _ < 2 ^ 64 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; decide

structure ScoredPrefix where
  proposals : List (PrefixProposal × Nat)
  classes : Nat
  penalties : List Nat

def ScoredPrefix.classify (p : ScoredPrefix) (j : Palette) : Palette :=
  ⟨((p.classes >>> (7 * j.val)) % 128) % paletteSize, Nat.mod_lt _ (by decide)⟩

def ScoredPrefix.paletteCacheCheck (p : ScoredPrefix) (palettes : List Nat) : Bool :=
  decide (palettes.Pairwise fun a b => a &&& b = 0) &&
    (List.finRange paletteSize).all fun j =>
      (palettes[(p.classify j).val]?.getD 0).testBit j.val

theorem ScoredPrefix.paletteCache_bit (p : ScoredPrefix) (palettes : List Nat)
    (h : p.paletteCacheCheck palettes = true) (g j : Palette) :
    (palettes[g.val]?.getD 0).testBit j.val = (p.classify j == g) := by
  obtain ⟨hd, hc⟩ := Bool.and_eq_true_iff.mp h
  have hd' := of_decide_eq_true hd
  let chosen := p.classify j
  have hj := List.all_eq_true.mp hc j (List.mem_finRange j)
  change (palettes[chosen.val]?.getD 0).testBit j.val = true at hj
  by_cases hg : chosen = g
  · simpa [chosen, hg] using hj
  · rw [show (p.classify j == g) = false by simpa [chosen] using hg]
    by_contra he
    have he' : (palettes[g.val]?.getD 0).testBit j.val = true := by simpa using he
    have nonempty (i : Palette) (hi : (palettes[i.val]?.getD 0).testBit j.val = true) :
        i.val < palettes.length := by
      by_contra hn
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hi
    have hchosen := nonempty chosen hj
    have hgvalid := nonempty g he'
    rw [List.getElem?_eq_getElem hchosen, Option.getD_some] at hj
    rw [List.getElem?_eq_getElem hgvalid, Option.getD_some] at he'
    have bad : (palettes[chosen.val] &&& palettes[g.val]).testBit j.val = true := by
      simp [Nat.testBit_and, hj, he']
    have heq : palettes[chosen.val] &&& palettes[g.val] = 0 := by
      rcases lt_trichotomy chosen g with hl | heq | hr
      · exact hd'.rel_getElem_of_lt hchosen hgvalid hl
      · exact (hg heq).elim
      · rw [Nat.land_comm]
        exact hd'.rel_getElem_of_lt hgvalid hchosen hr
    simp [heq] at bad

def ScoredPrefix.ballots (p : ScoredPrefix) (valid : Nat) (matrix : List (List (Nat × Nat × Nat))) :
    List (List Nat) :=
  matrix.zipIdx.map fun (row, r) => p.penalties.map (winnerFields r valid row)

def ScoredPrefix.base (p : ScoredPrefix) (ballots : List (List Nat)) : PrefixRoot :=
  let default := (p.proposals.head?.map Prod.fst).getD ⟨0, [], []⟩
  { proposal := fun r => (p.proposals[r.val]?.map Prod.fst).getD default
    classify := p.classify
    paletteMask := classMask p.classify
    paletteMask_bit := classMask_bit p.classify
    votes := fun g r => ((ballots[r.val]?.getD [])[g.val]?).getD 0 }

def ScoredPrefix.matrix (p : ScoredPrefix) (scores penalty : Nat) :
    List (List (Nat × Nat × Nat)) :=
  let options := p.proposals.map fun (r, cost) => PackedOption.mk r.swaps cost r.splitWord
  let stride := spreadRows 32 65536 1
  let guard := stride <<< 31
  comparisonRows guard (options.map (costFields scores stride (stride * penalty) guard))

/-- Build ballots from a short list of proposals. Scores construct the cover. -/
def ScoredPrefix.make (p : ScoredPrefix) (scores penalty valid : Nat) : PrefixRoot :=
  p.base (p.ballots valid (p.matrix scores penalty))

def ScoredPrefix.makeCached (p : ScoredPrefix) (scores penalty valid : Nat) (palettes : List Nat)
    (h : p.paletteCacheCheck palettes = true) : PrefixRoot :=
  { p.make scores penalty valid with
    paletteMask := fun g => palettes[g.val]?.getD 0
    paletteMask_bit := p.paletteCache_bit palettes h }

def forceList {A B : Type} (force : A → (A → B) → B) :
    List A → (List A → B) → B
  | [], k => k []
  | a :: as, k => force a fun b => forceList force as fun bs => k (b :: bs)

private theorem forceList_eq {A B : Type} (force : A → (A → B) → B)
    (h : ∀ a k, force a k = k a) (as : List A) (k : List A → B) :
    forceList force as k = k as := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => simp only [forceList, h, ih]

def forceCost {A : Type} (cost : CostFields) (k : CostFields → A) : A :=
  forceNat cost.base fun a =>
  forceNat cost.penalized fun b =>
  forceNat cost.guarded fun c =>
  forceNat cost.both fun d => k ⟨a,b,c,d⟩

private theorem forceCost_eq {A : Type} (cost : CostFields) (k : CostFields → A) :
    forceCost cost k = k cost := by
  cases cost
  simp only [forceCost, forceNat_eq]

def forceVotes {A : Type} (row : List (Nat × Nat × Nat))
    (k : List (Nat × Nat × Nat) → A) : A :=
  forceList (fun (a,b,c) next => forceNat a fun a => forceNat b fun b =>
    forceNat c fun c => next (a,b,c)) row k

private theorem forceVotes_eq {A : Type} (row : List (Nat × Nat × Nat))
    (k : List (Nat × Nat × Nat) → A) : forceVotes row k = k row := by
  unfold forceVotes
  apply forceList_eq
  rintro ⟨a,b,c⟩ next
  simp only [forceNat_eq]

/-- Share the packed comparisons among the palette groups and all tally operations. -/
def ScoredPrefix.withRoot {A : Type} (p : ScoredPrefix) (scores penalty valid : Nat)
    (palettes : List Nat) (h : p.paletteCacheCheck palettes = true) (k : PrefixRoot → A) : A :=
  let options := p.proposals.map fun (r, cost) => PackedOption.mk r.swaps cost r.splitWord
  let stride := spreadRows 32 65536 1
  let guard := stride <<< 31
  forceNat stride fun stride =>
  forceNat guard fun guard =>
  forceNat (stride * penalty) fun penaltyFields =>
  forceList forceCost (options.map (costFields scores stride penaltyFields guard)) fun costs =>
  forceList forceVotes (comparisonRows guard costs) fun matrix =>
    k { p.base (p.ballots valid matrix) with
        paletteMask := fun g => palettes[g.val]?.getD 0
        paletteMask_bit := p.paletteCache_bit palettes h }

theorem ScoredPrefix.withRoot_eq {A : Type} (p : ScoredPrefix) (scores penalty valid : Nat)
    (palettes : List Nat) (h : p.paletteCacheCheck palettes = true) (k : PrefixRoot → A) :
    p.withRoot scores penalty valid palettes h k = k (p.makeCached scores penalty valid palettes h) := by
  simp only [ScoredPrefix.withRoot, forceNat_eq, forceList_eq _ forceCost_eq,
    forceList_eq _ forceVotes_eq,
    ScoredPrefix.makeCached, ScoredPrefix.make, ScoredPrefix.matrix]

end Rubik.Cube.Slotnet61.Lookahead
