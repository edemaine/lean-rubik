module

public import Rubik.Slotnet61LookaheadRectangles
public import Rubik.Slotnet61LookaheadPackedCounts
public import Rubik.PackedDigitsFin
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

def tailGuards : Nat := encodeFin 32 (fun i : TailLane =>
  if (BitVec.ofFin i).cpop.toNat = 8 then 2 ^ 31 else 0)

theorem tailGuards_bit (i : TailLane) :
    tailGuards.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8) := by
  unfold tailGuards guardLane
  rw [encodeFin_testBit _ _ (by intro j; split <;> decide) _ _ (by decide)]
  simp only [i.isLt, dite_true]
  split
  · rename_i h
    simp only [h, decide_true]
    decide
  · rename_i h
    simp [h]

structure PrefixProposal where
  acts : List Nat
  swaps : List (Fin 16 × Fin 16)

def PrefixProposal.check (x : FirstMask) (r : PrefixProposal) : Bool :=
  firstPaletteCheck x r.acts &&
    (List.finRange paletteSize).all fun j => tailSwapCheck (j, x) (laneWord r.acts j.val) r.swaps

def PrefixProposal.route (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (j : Palette) : FirstRoute (j, x) :=
  FirstRoute.ofPalettePacket x r.acts (Bool.and_eq_true_iff.mp h).1 j

theorem PrefixProposal.route_tail (x : FirstMask) (r : PrefixProposal)
    (h : r.check x = true) (j : Palette) (k : CoarseTail) :
    tailLane (tailOrdinal ((r.route x h j).remaining (tailReference k))) =
      (eval bitSwap r.swaps (BitVec.ofFin (tailLane k))).toFin := by
  have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j (List.mem_finRange j)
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

structure PrefixRoot where
  proposal : ProposalIndex → PrefixProposal
  classify : Palette → Palette
  votes : Palette → ProposalIndex → Nat

def PrefixRoot.paletteMask (p : PrefixRoot) (g : Palette) : Nat :=
  (pack fun j : Palette => p.classify j == g).toNat

theorem PrefixRoot.paletteMask_bit (p : PrefixRoot) (g j : Palette) :
    (p.paletteMask g).testBit j.val = (p.classify j == g) := by
  rw [PrefixRoot.paletteMask, BitVec.testBit_toNat, getLsbD_pack]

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

def PrefixRoot.check (p : PrefixRoot) (x : FirstMask) (valid : Nat) : Bool :=
  ((List.finRange 8).all fun r => (p.proposal r).check x) &&
    (List.finRange paletteSize).all fun g =>
      p.paletteMask g == 0 || p.union g &&& valid == valid

theorem PrefixRoot.proposal_ok (p : PrefixRoot) (x : FirstMask) {valid : Nat}
    (h : p.check x valid = true) (r : ProposalIndex) : (p.proposal r).check x = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 r (List.mem_finRange r)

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

end Rubik.Cube.Slotnet61.Lookahead
