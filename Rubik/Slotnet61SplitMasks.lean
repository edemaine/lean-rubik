module

public import Rubik.Slotnet61ChoiceWords
public import Rubik.Slotnet61ColorSampling
public import Rubik.Slotnet61PhysicalRouting
import Mathlib.Tactic

/-! The first split depends only on its first eight marked wires. After it
routes, the second split sees a balanced binary mask on the other sixteen. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network

def firstFlag (c : Color) : Bool := decide (c = 0 ∨ c = 1)
def secondFlag (c : Color) : Bool := decide (c = 2 ∨ c = 3)

private theorem firstFlag_target : pack (firstFlag ∘ orbitTarget) = 255#24 := by decide

def firstInput (q : BalancedColoring) : EightMask 24 :=
  ⟨pack (firstFlag ∘ q.val), by
    rw [q.property.cpop_pack firstFlag, firstFlag_target]
    decide⟩

noncomputable section

def firstSplitSwaps (x : EightMask 24) : List (Fin 24 × Fin 24) :=
  chosenSwaps split24 (split24ChoiceWord x)

def splitColoring (q : BalancedColoring) : BalancedColoring :=
  ⟨eval colorSwap (firstSplitSwaps (firstInput q)) q.val,
    q.property.trans ⟨_, colorSwap_word _ _⟩⟩

theorem firstFlag_splitColoring (q : BalancedColoring) :
    pack (firstFlag ∘ (splitColoring q).val) = 255#24 := by
  change pack (firstFlag ∘ eval colorSwap (firstSplitSwaps (firstInput q)) q.val) = _
  rw [packing_commutes]
  exact split24ChoiceWord_routes (firstInput q)

def leftColoring (q : BalancedColoring) : Fin 8 → Color :=
  (splitColoring q).val ∘ Fin.castAdd 16

def rightColoring (q : BalancedColoring) : Fin 16 → Color :=
  (splitColoring q).val ∘ Fin.natAdd 8

theorem splitColoring_reorders (q : BalancedColoring) :
    Reorders (pairTarget 0 1) (leftColoring q) ∧ Reorders tailTarget (rightColoring q) := by
  have hl (i : Fin 8) : firstFlag (pairTarget 0 1 i) = true := by
    fin_cases i <;> decide
  have hr (i : Fin 16) : firstFlag (tailTarget i) = false := by
    fin_cases i <;> decide
  have hp := (firstFlag_splitColoring q).trans firstFlag_target.symm
  have hf : firstFlag ∘ (splitColoring q).val = firstFlag ∘ orbitTarget := by
    funext i
    simpa only [getLsbD_pack] using
      congrArg (fun v : BitVec 24 => v.getLsbD i.val) hp
  exact (splitColoring q).property.restrict firstFlag hl hr hf

theorem rightColoring_reorders (q : BalancedColoring) : Reorders tailTarget (rightColoring q) :=
  (splitColoring_reorders q).2

private theorem secondFlag_tailTarget : pack (secondFlag ∘ tailTarget) = 255#16 := by decide

def secondInput (q : BalancedColoring) : EightMask 16 :=
  ⟨pack (secondFlag ∘ rightColoring q), by
    rw [(rightColoring_reorders q).cpop_pack secondFlag, secondFlag_tailTarget]
    decide⟩

def inputPair (q : BalancedColoring) : EightMask 24 × EightMask 16 := (firstInput q, secondInput q)

private def fullMask : EightMask 24 := ⟨255#24, by decide⟩

private def tailMask (q : BalancedColoring) : BitVec 16 :=
  pack (secondFlag ∘ q.val ∘ Fin.natAdd 8)

def permuteColoring (p : Equiv.Perm (Fin 24)) : Equiv.Perm BalancedColoring where
  toFun q := ⟨q.val ∘ p, q.property.trans ⟨p, rfl⟩⟩
  invFun q := ⟨q.val ∘ p.symm, q.property.trans ⟨p.symm, rfl⟩⟩
  left_inv q := Subtype.ext (by funext i; simp)
  right_inv q := Subtype.ext (by funext i; simp)

private def swapColoring (swaps : List (Fin 24 × Fin 24)) : Equiv.Perm BalancedColoring :=
  permuteColoring (wirePermutation swaps).symm

private theorem swapColoring_val (swaps : List (Fin 24 × Fin 24)) (q : BalancedColoring) :
    (swapColoring swaps q).val = eval colorSwap swaps q.val :=
  (colorSwap_word swaps q.val).symm

private theorem firstInput_swapColoring (swaps : List (Fin 24 × Fin 24)) (q : BalancedColoring) :
    (firstInput (swapColoring swaps q)).val = eval bitSwap swaps (firstInput q).val := by
  change pack (firstFlag ∘ (swapColoring swaps q).val) = _
  rw [swapColoring_val, packing_commutes]
  rfl

private theorem firstInput_iff_canonical (x : EightMask 24) (q : BalancedColoring) :
    firstInput q = x ↔ firstInput (swapColoring (firstSplitSwaps x) q) = fullMask := by
  have hroute := split24ChoiceWord_routes x
  change eval bitSwap (firstSplitSwaps x) x.val = fullMask.val at hroute
  constructor
  · intro he
    apply Subtype.ext
    rw [firstInput_swapColoring, he, hroute]
  · intro he
    apply Subtype.ext
    apply (eval bitSwap (firstSplitSwaps x)).injective
    rw [← firstInput_swapColoring, he, hroute]

private theorem splitColoring_eq (q : BalancedColoring) (x : EightMask 24)
    (h : firstInput q = x) :
    splitColoring q = swapColoring (firstSplitSwaps x) q := by
  apply Subtype.ext
  rw [swapColoring_val]
  change eval colorSwap (firstSplitSwaps (firstInput q)) q.val = _
  rw [h]

set_option maxHeartbeats 1000000 in
private def paired_fiber_equiv (x : EightMask 24) (y : EightMask 16) :
    {q : BalancedColoring // inputPair q = (x, y)} ≃
      {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = y.val} := by
  refine Equiv.subtypeEquiv (swapColoring (firstSplitSwaps x)) ?_
  intro q
  have he (hx : firstInput q = x) :
      (secondInput q).val = tailMask (swapColoring (firstSplitSwaps x) q) := by
    exact congrArg tailMask (splitColoring_eq q x hx)
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    refine ⟨(firstInput_iff_canonical x q).mp hx, ?_⟩
    rw [← he hx]
    exact congrArg Subtype.val hy
  · rintro ⟨ha, hb⟩
    have hx := (firstInput_iff_canonical x q).mpr ha
    exact Prod.ext hx (Subtype.ext ((he hx).trans hb))

private def liftRightSwaps (swaps : List (Fin 16 × Fin 16)) : List (Fin 24 × Fin 24) :=
  swaps.map fun s => (s.1.natAdd 8, s.2.natAdd 8)

private theorem tailMask_rightSwaps (swaps : List (Fin 16 × Fin 16)) (q : BalancedColoring) :
    tailMask (swapColoring (liftRightSwaps swaps) q) = eval bitSwap swaps (tailMask q) := by
  unfold tailMask
  rw [swapColoring_val]
  have ha := congrArg (fun p : Equiv.Perm (Fin 24 → Color) => p q.val)
    (lift_right_word (n := 8) (C := Color) swaps).symm
  change eval colorSwap (liftRightSwaps swaps) q.val =
    onRight (n := 8) (eval colorSwap swaps) q.val at ha
  rw [ha]
  have hright :
      (onRight (n := 8) (eval (colorSwap (C := Color)) swaps) q.val) ∘ Fin.natAdd 8 =
        eval colorSwap swaps (q.val ∘ Fin.natAdd 8) := by
    funext i
    change Fin.addCases (motive := fun _ => Color) (q.val ∘ Fin.castAdd 16)
        (eval colorSwap swaps (q.val ∘ Fin.natAdd 8)) (i.natAdd 8) = _
    exact Fin.addCases_right i
  change pack (secondFlag ∘ ((onRight (n := 8) (eval colorSwap swaps) q.val) ∘ Fin.natAdd 8)) = _
  rw [hright, packing_commutes]

private theorem swap_right_fixed_first (s : Fin 16 × Fin 16) :
    bitSwap (s.1.natAdd 8, s.2.natAdd 8) fullMask.val = fullMask.val := by
  have hzero (i : Fin 16) : (255#24).getLsbD (i.natAdd 8).val = false := by
    change (255 : ℕ).testBit (i.natAdd 8).val = false
    apply Nat.testBit_lt_two_pow
    exact (show 255 < 2 ^ 8 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
  change swapBits (s.1.natAdd 8) (s.2.natAdd 8) 255#24 = 255#24
  simp only [swapBits, hzero, ite_true]

private theorem eval_right_fixed_first (swaps : List (Fin 16 × Fin 16)) :
    eval bitSwap (liftRightSwaps swaps) fullMask.val = fullMask.val := by
  induction swaps with
  | nil => rfl
  | cons s ss ih =>
    simp only [liftRightSwaps, List.map_cons, eval_cons, Equiv.Perm.mul_apply,
      swap_right_fixed_first]
    exact ih

private theorem canonical_after_rightSwaps (swaps : List (Fin 16 × Fin 16)) (q : BalancedColoring) :
    firstInput q = fullMask ↔ firstInput (swapColoring (liftRightSwaps swaps) q) = fullMask := by
  constructor
  · intro h
    apply Subtype.ext
    rw [firstInput_swapColoring, h, eval_right_fixed_first]
  · intro h
    apply Subtype.ext
    apply (eval bitSwap (liftRightSwaps swaps)).injective
    rw [← firstInput_swapColoring, h, eval_right_fixed_first]

private def rightPath (x y : EightMask 16) : List (Fin 16 × Fin 16) :=
  chosenSwaps split16 (split16ChoiceWord x) ++ (chosenSwaps split16 (split16ChoiceWord y)).reverse

private theorem rightPath_routes (x y : EightMask 16) :
    eval bitSwap (rightPath x y) x.val = y.val := by
  have hinv (s : Fin 16 × Fin 16) : bitSwap (id s) = (bitSwap s)⁻¹ := by
    apply Equiv.ext
    intro i
    rfl
  have hreverse (swaps : List (Fin 16 × Fin 16)) :
      eval bitSwap swaps.reverse = (eval bitSwap swaps)⁻¹ := by
    simpa [undo] using eval_undo bitSwap id hinv swaps
  rw [rightPath, eval_append, Equiv.Perm.mul_apply, split16ChoiceWord_routes, hreverse]
  change (eval bitSwap (chosenSwaps split16 (split16ChoiceWord y))).symm 255#16 = y.val
  rw [Equiv.symm_apply_eq]
  exact (split16ChoiceWord_routes y).symm

private def canonical_fiber_equiv (y z : EightMask 16) :
    {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = y.val} ≃
      {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = z.val} := by
  refine Equiv.subtypeEquiv (swapColoring (liftRightSwaps (rightPath y z))) ?_
  intro q
  rw [← canonical_after_rightSwaps, tailMask_rightSwaps]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    rw [h, rightPath_routes]
  · intro h
    apply (eval bitSwap (rightPath y z)).injective
    rwa [rightPath_routes]

/-- The two successive binary inputs have a uniform joint distribution
under uniform balanced colors. All pairs of masks have equally large fibers. -/
theorem inputPair_fibers_equal (x y : EightMask 24 × EightMask 16) :
    Nat.card {q : BalancedColoring // inputPair q = x} =
      Nat.card {q : BalancedColoring // inputPair q = y} := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  exact Nat.card_congr ((paired_fiber_equiv x₁ x₂).trans
    ((canonical_fiber_equiv x₂ y₂).trans (paired_fiber_equiv y₁ y₂).symm))

private theorem cancel_pair_left {a b c d e : ℕ} (h : a * (b * c) = d * c * e)
    (hc : c ≠ 0) : a * b = d * e := by
  rw [← Nat.mul_assoc, Nat.mul_right_comm d c e] at h
  exact mul_right_cancel₀ hc h

private theorem cancel_pair_right {a b c d e : ℕ} (h : a * (b * c) = b * d * e)
    (hb : b ≠ 0) : a * c = d * e := by
  rw [Nat.mul_comm b c, Nat.mul_comm b d] at h
  exact cancel_pair_left h hb

theorem firstInput_filter_card (test : EightMask 24 → Bool) :
    (Finset.univ.filter fun q : BalancedColoring => test (firstInput q)).card *
      Fintype.card (EightMask 24) =
    (Finset.univ.filter fun x : EightMask 24 => test x).card * Fintype.card BalancedColoring := by
  let ref : EightMask 24 × EightMask 16 := (fullMask, ⟨255#16, by decide⟩)
  have h := filter_card_of_equal_fibers inputPair ref (fun x => test x.1)
    (fun x => inputPair_fibers_equal x ref)
  have heq : (Finset.univ.filter fun x : EightMask 24 × EightMask 16 => test x.1) =
      (Finset.univ.filter fun x : EightMask 24 => test x).product (Finset.univ : Finset (EightMask 16)) := by
    ext x
    simp
  have hp : ((Finset.univ.filter fun x : EightMask 24 => test x).product
        (Finset.univ : Finset (EightMask 16))).card = _ := Finset.card_product _ _
  rw [heq, Fintype.card_prod, hp, Finset.card_univ] at h
  have hpos : Fintype.card (EightMask 16) ≠ 0 := by rw [eightMask_card]; decide
  exact cancel_pair_left h hpos

theorem secondInput_filter_card (test : EightMask 16 → Bool) :
    (Finset.univ.filter fun q : BalancedColoring => test (secondInput q)).card *
      Fintype.card (EightMask 16) =
    (Finset.univ.filter fun x : EightMask 16 => test x).card * Fintype.card BalancedColoring := by
  let ref : EightMask 24 × EightMask 16 := (fullMask, ⟨255#16, by decide⟩)
  have h := filter_card_of_equal_fibers inputPair ref (fun x => test x.2)
    (fun x => inputPair_fibers_equal x ref)
  have heq : (Finset.univ.filter fun x : EightMask 24 × EightMask 16 => test x.2) =
      (Finset.univ : Finset (EightMask 24)).product (Finset.univ.filter fun x : EightMask 16 => test x) := by
    ext x
    simp
  have hp : ((Finset.univ : Finset (EightMask 24)).product
        (Finset.univ.filter fun x : EightMask 16 => test x)).card = _ := Finset.card_product _ _
  rw [heq, Fintype.card_prod, hp, Finset.card_univ] at h
  have hpos : Fintype.card (EightMask 24) ≠ 0 := by rw [eightMask_card]; decide
  exact cancel_pair_right h hpos


end

end Rubik.Cube.Slotnet61
