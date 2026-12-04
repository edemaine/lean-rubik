module

public import Rubik.Slotnet61LookaheadMultiplicity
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

end Rubik.Cube.Slotnet61.Lookahead
