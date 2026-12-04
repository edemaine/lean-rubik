module

public import Rubik.Slotnet61LookaheadMultiplicity
public import Rubik.Slotnet61LookaheadSparseCertificate
import all Rubik.Slotnet61LookaheadEligibility
public import Rubik.PackedPlaneArithmetic
import all Rubik.PackedFieldPerm
import all Rubik.Slotnet61LookaheadMultiplicity
import all Rubik.Slotnet61LookaheadFirstGoodPrefix
import Mathlib.Tactic

/-! Sum labelled proposal multiplicities in each coarse bucket before
applying the corrections for exceptional palettes. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedDigits

/-- Sum the weights stored at selected lanes. -/
def maskMass (width : Nat) (weight : List Nat) (selected : Nat) : Nat :=
  sumLanesPow width (weight.map (· &&& selected))

theorem maskMass_eq (width : Nat) (weight : List Nat) (selected : Nat) :
    maskMass width weight selected =
      ∑ i : Fin (2 ^ width), if selected.testBit i.val then planeCount i.val weight else 0 := by
  have read (i : Nat) : planeCount i (weight.map (· &&& selected)) =
      if selected.testBit i then planeCount i weight else 0 := by
    induction weight with
    | nil => simp [planeCount]
    | cons p ps ih =>
      cases h : selected.testBit i <;>
        simp only [List.map_cons, planeCount, Nat.testBit_and, h, Bool.and_false, Bool.and_true,
          Bool.toNat_false, ih, ite_true, Bool.false_eq_true, ite_false, mul_zero, add_zero]
  rw [maskMass, sumLanesPow_eq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => read i.val

/-- Only the selected lanes contribute to a weighted label count. -/
def maskProductMass (width : Nat) (right : List Nat) (selected : Nat) : List Nat → Nat
  | [] => 0
  | bit :: rest => maskMass width right (selected &&& bit) + 2 * maskProductMass width right selected rest

theorem maskProductMass_eq (width : Nat) (left right : List Nat) (selected : Nat) :
    maskProductMass width right selected left = ∑ i : Fin (2 ^ width),
      if selected.testBit i.val then planeCount i.val left * planeCount i.val right else 0 := by
  induction left with
  | nil => simp [maskProductMass, planeCount]
  | cons bit rest ih =>
    rw [maskProductMass, maskMass_eq, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Nat.testBit_and, planeCount]
    cases selected.testBit i.val <;> cases bit.testBit i.val <;> simp <;> ring

private theorem planeCount_shift (offset lane : Nat) (data : List Nat) :
    planeCount lane (data.map (· >>> offset)) = planeCount (offset + lane) data := by
  induction data with
  | nil => rfl
  | cons p rest ih => simp only [List.map_cons, planeCount, Nat.testBit_shiftRight, ih]

private theorem sum_chunks (chunks width : Nat) (f : Nat → Nat) :
    (∑ b ∈ Finset.range chunks, ∑ i ∈ Finset.range width, f (b * width + i)) =
      ∑ i ∈ Finset.range (chunks * width), f i := by
  induction chunks with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- Use smaller bitmap sums to keep the verifier's memory bounded. -/
def chunkedMaskMass (base chunks : Nat) (weight : List Nat) (selected : Nat) : Nat :=
  ∑ b ∈ Finset.range chunks,
    maskMass base (weight.map (· >>> (b * 2 ^ base)))
      ((selected >>> (b * 2 ^ base)) % 2 ^ (2 ^ base))

theorem chunkedMaskMass_eq (base chunks : Nat) (weight : List Nat) (selected : Nat) :
    chunkedMaskMass base chunks weight selected =
      ∑ i ∈ Finset.range (chunks * 2 ^ base), if selected.testBit i then planeCount i weight else 0 := by
  have clip (data : Nat) (i : Fin (2 ^ base)) :
      (data % 2 ^ (2 ^ base)).testBit i.val = data.testBit i.val := by
    simp only [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  simp only [chunkedMaskMass, maskMass_eq, clip, Nat.testBit_shiftRight, planeCount_shift]
  let f (i : Nat) := if selected.testBit i then planeCount i weight else 0
  change (∑ c ∈ Finset.range chunks, ∑ i : Fin (2 ^ base), f (c * 2 ^ base + i.val)) = _
  rw [← sum_chunks chunks (2 ^ base) f]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Fin.sum_univ_eq_sum_range]

/-- The same chunking for the product of two digit tables at selected rows. -/
def chunkedProductMass (base chunks : Nat) (a b : List Nat) (selected : Nat) : Nat :=
  ∑ c ∈ Finset.range chunks, maskProductMass base (b.map (· >>> (c * 2 ^ base)))
    ((selected >>> (c * 2 ^ base)) % 2 ^ (2 ^ base)) (a.map (· >>> (c * 2 ^ base)))

theorem chunkedProductMass_eq (base chunks : Nat) (a b : List Nat) (selected : Nat) :
    chunkedProductMass base chunks a b selected =
      ∑ i ∈ Finset.range (chunks * 2 ^ base),
        if selected.testBit i then planeCount i a * planeCount i b else 0 := by
  have clip (data : Nat) (i : Fin (2 ^ base)) :
      (data % 2 ^ (2 ^ base)).testBit i.val = data.testBit i.val := by
    simp only [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  simp only [chunkedProductMass, maskProductMass_eq, clip, Nat.testBit_shiftRight, planeCount_shift]
  let f (i : Nat) := if selected.testBit i then planeCount i a * planeCount i b else 0
  change (∑ c ∈ Finset.range chunks, ∑ i : Fin (2 ^ base), f (c * 2 ^ base + i.val)) = _
  rw [← sum_chunks chunks (2 ^ base) f]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Fin.sum_univ_eq_sum_range]

private theorem maskedPlaneCount (selected lane : Nat) (data : List Nat) :
    planeCount lane (data.map (· &&& selected)) =
      if selected.testBit lane then planeCount lane data else 0 := by
  induction data with
  | nil => simp [planeCount]
  | cons bit tail ih =>
    cases sel : selected.testBit lane <;>
      simp [planeCount, Nat.testBit_and, sel, ih]

/-- Choose the first table at marked lanes and the second at the remaining
active lanes. -/
def choosePlanes (active marked : Nat) (yes no : List Nat) : List Nat :=
  addPlaneCounts 0 (yes.map (· &&& marked)) (no.map (· &&& (active ^^^ (active &&& marked))))

theorem planeCount_choosePlanes (active marked lane : Nat) (ha : active.testBit lane = true)
    (yes no : List Nat) :
    planeCount lane (choosePlanes active marked yes no) =
      if marked.testBit lane then planeCount lane yes else planeCount lane no := by
  simp only [choosePlanes, planeCount_addPlaneCounts, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add,
    maskedPlaneCount, Nat.testBit_and, Nat.testBit_xor, ha, Bool.true_and]
  cases marked.testBit lane <;> simp

/-- Coalesced palette runs supply the two bad counts. The fallback is
exactly the lane where subtraction leaves zero preferred proposals. -/
def packedEligible (active : Nat) (total totalOn bad badOn : List Nat) : List Nat × List Nat :=
  forcePlanes (subtractPlanes 6 active total bad) fun preferred =>
    forceNat (selectCount preferred 0 active) fun fallback =>
      (choosePlanes active fallback total preferred,
       choosePlanes active fallback totalOn (subtractPlanes 6 active totalOn badOn))

theorem packedEligible_sound (active lane : Nat) (total totalOn bad badOn : List Nat)
    (ha : active.testBit lane = true)
    (hsize : planeCount lane total < 64) (hsizeOn : planeCount lane totalOn < 64)
    (hbad : planeCount lane bad ≤ planeCount lane total)
    (hbadOn : planeCount lane badOn ≤ planeCount lane totalOn) :
    let e := packedEligible active total totalOn bad badOn
    (planeCount lane e.1, planeCount lane e.2) =
      eligibleCount (planeCount lane total) (planeCount lane bad)
        (planeCount lane totalOn) (planeCount lane badOn) := by
  have cut := planeCount_subtractPlanes 6 active lane total bad ha hsize hbad
  have label := planeCount_subtractPlanes 6 active lane totalOn badOn ha hsizeOn hbadOn
  have zero : planeCount lane total - planeCount lane bad = 0 ↔
      planeCount lane bad = planeCount lane total := by omega
  simp only [packedEligible, forcePlanes_eq, forceNat_eq, planeCount_choosePlanes _ _ _ ha,
    selectCount_testBit, ha, Bool.true_and, decide_eq_true_eq, cut, label, zero, eligibleCount]
  split <;> rfl

/-- Every bad-palette continuation is a successful coarse continuation. -/
theorem paletteBadCount_le (stages : List (SwapOptions 24)) (state : PaletteState) :
    continuationCount firstPaletteTerminal (stages.map paletteStep) state ≤
      routeMultiplicityCount 255#24 stages state.1 := by
  induction stages generalizing state with
  | nil =>
    simp only [List.map_nil, continuationCount, firstPaletteTerminal, routeMultiplicityCount]
    by_cases h : state.1 = 255#24
    · cases (badPaletteMasks 0).contains state.2.toNat <;> simp [h]
    · simp [h]
  | cons stage rest ih =>
    exact Nat.add_le_add (ih (paletteStep stage false state)) (ih (paletteStep stage true state))

/-- The label count at the cut comes from the single selected stage-two
branch, followed by the ordinary suffix counts. -/
def cutLabelPlanes (label : Bool) : List Nat :=
  (routeCountPlanes 255#24 (split24.drop 3)).map
    (preimageSteps (split24[2] label))

private theorem cutLabelPlanes_sound (label : Bool) (x : BitVec 24) :
    planeCount x.toNat (cutLabelPlanes label) =
      routeMultiplicityCount 255#24 (split24.drop 3) (eval bitSwap (split24[2] label) x) := by
  rw [cutLabelPlanes, planeCount_preimageSteps, routeCountPlanes_sound]

def firstGoodInputLabelPlanes (label : Bool) : List Nat :=
  (cutLabelPlanes label).map firstGoodPrefixPreimage

/-- Distribute the mass of all occurrences of the label among the coarse
multiplicity buckets of the two-decision prefix. -/
def firstGoodLabelMass (label : Bool) (bucket : Nat) : Nat :=
  let total := (routeCountPlanes 255#24 (split24.drop 2)).map firstGoodPrefixPreimage
  let labelled := firstGoodInputLabelPlanes label
  maskMass 24 labelled (selectCount total bucket (weightBitmap 24 8))

theorem firstGoodLabelMass_sound (label : Bool) (bucket : Nat) :
    firstGoodLabelMass label bucket =
      ∑ i : Fin (2 ^ 24), let x := BitVec.ofFin i; if x.cpop.toNat = 8 ∧
          routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = bucket then
        routeMultiplicityCount 255#24 (split24.drop 3)
          (eval bitSwap (split24[2] label) (firstGoodAfterPrefix x))
      else 0 := by
  have read (ps : List Nat) (x : BitVec 24) :
      planeCount x.toNat (ps.map firstGoodPrefixPreimage) =
        planeCount (firstGoodAfterPrefix x).toNat ps := by
    induction ps with
    | nil => rfl
    | cons p rest ih => simp only [List.map_cons, planeCount, firstGoodPrefixPreimage_testBit, ih]
  rw [firstGoodLabelMass, maskMass_eq]
  unfold firstGoodInputLabelPlanes
  apply Finset.sum_congr rfl
  intro i _
  let x := BitVec.ofFin i
  change (if (selectCount _ bucket (weightBitmap 24 8)).testBit x.toNat then
    planeCount x.toNat _ else 0) = _
  rw [selectCount_testBit, weightBitmap_testBit, read, read, cutLabelPlanes_sound, routeCountPlanes_sound]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rfl


private def prefixWord (a b : Bool) : List (Fin 24 × Fin 24) := stage0 a ++ stage1 b

private theorem prefixWord_apply (x : BitVec 24) :
    eval bitSwap (prefixWord (firstGoodPrefix x).1 (firstGoodPrefix x).2) x = firstGoodAfterPrefix x := by
  rw [prefixWord, eval_append, Equiv.Perm.mul_apply]
  rfl

private theorem reverseSwaps {n : Nat} (swaps : List (Fin n × Fin n)) (x : BitVec n) :
    eval bitSwap swaps.reverse x = (eval bitSwap swaps).symm x := by
  apply (eval bitSwap swaps).injective
  rw [Equiv.apply_symm_apply]
  induction swaps with
  | nil => rfl
  | cons s tail ih =>
    rcases s with ⟨a,b⟩
    simp only [List.reverse_cons, eval_append, eval_cons, Equiv.Perm.mul_apply]
    change eval bitSwap tail (swapBits a b (swapBits a b (eval bitSwap tail.reverse x))) = x
    rw [swapBits_involutive, ih]

open Finset in
/-- A transported weight table can be scored in the output coordinates.
The right-hand side counts each weight at its original input lane. -/
theorem maskProductMass_transport {width : Nat} (swaps : List (Fin width × Fin width))
    (weights scores : List Nat) :
    maskProductMass width scores ((1 <<< (2 ^ width)) - 1)
      (weights.map (preimageSteps swaps.reverse)) =
      ∑ i : Fin (2 ^ width), planeCount i.val weights *
        planeCount (eval bitSwap swaps (BitVec.ofFin i)).toNat scores := by
  let p := eval bitSwap swaps
  let perm : Equiv.Perm (Fin (2 ^ width)) :=
    { toFun := fun i => (p (BitVec.ofFin i)).toFin
      invFun := fun i => (p.symm (BitVec.ofFin i)).toFin
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
  have maskBit (i : Fin (2 ^ width)) : (((1 : Nat) <<< (2 ^ width)) - 1).testBit i.val = true := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
  simp only [maskProductMass_eq, maskBit, ite_true]
  rw [← Equiv.sum_comp perm]
  apply sum_congr rfl
  intro i _
  change planeCount (p (BitVec.ofFin i)).toNat (weights.map (preimageSteps swaps.reverse)) *
    planeCount (p (BitVec.ofFin i)).toNat scores = _
  rw [planeCount_preimageSteps, reverseSwaps]
  exact congrArg (fun x : BitVec width => planeCount x.toNat weights *
    planeCount (p (BitVec.ofFin i)).toNat scores) (p.symm_apply_apply (BitVec.ofFin i))

private def prefixInputSet (a b : Bool) : Nat :=
  let first := if a then dropBits (weightBitmap 24 8) preferOffFirst else
    weightBitmap 24 8 &&& preferOffFirst
  let second := preimageSteps (stage0 a) preferOnSecond
  if b then first &&& second else dropBits first second

private theorem prefixInputSet_testBit (a b : Bool) (x : BitVec 24) :
    (prefixInputSet a b).testBit x.toNat = true ↔
      x.cpop.toNat = 8 ∧ firstGoodPrefix x = (a, b) := by
  cases a <;> cases b <;>
    simp only [prefixInputSet, Bool.false_eq_true, ↓reduceIte, dropBits_testBit,
      Nat.testBit_and, weightBitmap_testBit, preimageSteps_eq, stagePreimageBitmap_testBit,
      Bool.and_eq_true, decide_eq_true_eq, firstGoodPrefix, Prod.mk.injEq] <;>
    cases h : preferOffFirst.testBit x.toNat <;> simp [h, and_assoc]

/-- Count how many original first masks reach each cut after the fixed prefix.
Each branch is injective, so each can contribute at most one per cut. -/
def cutWeightPlanes : List Nat :=
  sumPlaneCounts ([false, true].flatMap fun a => [false, true].map fun b =>
    [preimageSteps (prefixWord a b).reverse (prefixInputSet a b)])

private theorem prefixBranch_sum (a b : Bool) (target : BitVec 24) :
    (∑ i : Fin (2 ^ 24), let x := BitVec.ofFin i
      if (x.cpop.toNat = 8 ∧ firstGoodPrefix x = (a,b)) ∧ eval bitSwap (prefixWord a b) x = target
      then 1 else 0) =
    ((prefixInputSet a b).testBit ((eval bitSwap (prefixWord a b)).symm target).toNat).toNat := by
  let e := eval bitSwap (prefixWord a b)
  let k := (e.symm target).toFin
  classical
  rw [Finset.sum_eq_single k]
  · have x : BitVec.ofFin k = e.symm target := BitVec.eq_of_toNat_eq rfl
    change (if ((BitVec.ofFin k).cpop.toNat = 8 ∧ firstGoodPrefix (BitVec.ofFin k) = (a,b)) ∧
      e (BitVec.ofFin k) = target then 1 else 0) = _
    rw [x, e.apply_symm_apply]
    simp only [and_true, ← prefixInputSet_testBit a b]
    cases (prefixInputSet a b).testBit (e.symm target).toNat <;> rfl
  · intro i _ hi
    have he : e (BitVec.ofFin i) ≠ target := by
      intro eq
      exact hi (congrArg BitVec.toFin (e.eq_symm_apply.mpr eq))
    change (if (_ ∧ e (BitVec.ofFin i) = target) then 1 else 0) = 0
    simp [he]
  · simp

/-- The header weight is the cardinality of the prefix fiber of its cut. -/
theorem cutWeightPlanes_sound (target : BitVec 24) :
    planeCount target.toNat cutWeightPlanes =
      ∑ i : Fin (2 ^ 24), let x := BitVec.ofFin i
        if x.cpop.toNat = 8 ∧ firstGoodAfterPrefix x = target then 1 else 0 := by
  classical
  let term (a b : Bool) (i : Fin (2 ^ 24)) : Nat :=
    let x := BitVec.ofFin i
    if (x.cpop.toNat = 8 ∧ firstGoodPrefix x = (a,b)) ∧ eval bitSwap (prefixWord a b) x = target
    then 1 else 0
  have part (i : Fin (2 ^ 24)) :
      (if (BitVec.ofFin i).cpop.toNat = 8 ∧ firstGoodAfterPrefix (BitVec.ofFin i) = target then 1 else 0) =
        ∑ a : Bool, ∑ b : Bool, term a b i := by
    have actual := prefixWord_apply (BitVec.ofFin i)
    cases h : firstGoodPrefix (BitVec.ofFin i) with
    | mk a b =>
      rw [h] at actual
      simp only [Fintype.sum_bool, term, h, Prod.mk.injEq]
      cases a <;> cases b <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false,
        false_and, and_false, and_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
  simp only [part]
  rw [Finset.sum_comm]
  conv_rhs => enter [2, a]; rw [Finset.sum_comm]
  simp only [term, prefixBranch_sum]
  simp only [Fintype.sum_bool]
  simp [cutWeightPlanes, planeCount_sumPlaneCounts, planeCount, preimageSteps_eq,
    stagePreimageBitmap_testBit, reverseSwaps, Nat.add_assoc, Nat.add_comm]

open Finset in
/-- A packed comparison followed by a population count counts the lanes
whose score exceeds the threshold. -/
theorem countAbove_sound (size logWidth cutoff : Nat) (data : List Nat)
    (bound : size ≤ 2 ^ logWidth) :
    sumLanesPow logWidth [(comparePlanes ((1 <<< size) - 1) data cutoff).2] =
      (univ.filter fun i : Fin size => cutoff < planeCount i.val data).card := by
  rw [sumLanesPow_eq, card_filter]
  let event (i : Nat) := if cutoff < planeCount i data then 1 else 0
  change _ = ∑ i : Fin size, event i.val
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i ∈ range (2 ^ logWidth), if i < size then event i else 0 := by
      apply sum_congr rfl
      intro i _
      have read := (comparePlanes_testBit ((1 <<< size) - 1) data cutoff i).2
      simp only [planeCount, Nat.mul_zero, Nat.add_zero]
      rw [read]
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, event]
      by_cases hi : i < size <;> by_cases ht : cutoff < planeCount i data <;> simp [hi, ht]
    _ = ∑ i ∈ range size, if i < size then event i else 0 := by
      symm
      apply sum_subset (range_mono bound)
      intro i _ h
      rw [ite_eq_right (fun small : i < size => h (mem_range.mpr small))]
    _ = _ := sum_congr rfl fun i hi => by simp [mem_range.mp hi]

end Rubik.Cube.Slotnet61.Lookahead
