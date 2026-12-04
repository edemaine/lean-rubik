module

public import Rubik.PackedFieldPerm
public import Rubik.PackedPlaneCounts
import Mathlib.Tactic

/-! Compare each packed key with its predecessor using the same operations
at every lane. The columns run from the least to most significant digit. -/

@[expose] public section

namespace Rubik.Network

open PackedDigits

/-- Return the masks of equal and decreasing neighbors, respectively.
Only specified lanes participate in the comparison. -/
def adjacentComparisons (active : Nat) : List Nat → Nat × Nat
  | [] => (active, 0)
  | digit :: digits =>
    let (equal, decreases) := adjacentComparisons active digits
    forceNat (digit <<< 1) fun previous =>
      forceNat (equal ^^^ (equal &&& (digit ^^^ previous))) fun same =>
        let weak := equal &&& previous
        (same, decreases ||| (weak ^^^ (weak &&& digit)))

private theorem compareDigits (active before after : Bool) (a b : Nat) :
    let more := active && decide (b < a)
    let tie := active && decide (a = b)
    let weak := tie && before
    (tie ^^ (tie && (after ^^ before))) =
      (active && decide (before.toNat + 2 * a = after.toNat + 2 * b)) ∧
      (more || (weak ^^ (weak && after))) =
        (active && decide (after.toNat + 2 * b < before.toNat + 2 * a)) := by
  have equal :
      before.toNat + 2 * a = after.toNat + 2 * b ↔ a = b ∧ before = after := by
    cases before <;> cases after <;> simp <;> omega
  have greater : after.toNat + 2 * b < before.toNat + 2 * a ↔
      b < a ∨ (a = b ∧ before = true ∧ after = false) := by
    cases before <;> cases after <;> simp <;> omega
  simp only [equal, greater]
  by_cases eq : a = b <;> by_cases gt : b < a <;> cases active <;> cases before <;> cases after <;>
    simp [eq, gt]

theorem adjacentComparisons_testBit (active : Nat) (digits : List Nat) (i : Nat) :
    let tests := adjacentComparisons active digits
    tests.1.testBit (i + 1) =
      (active.testBit (i + 1) && decide (planeCount i digits = planeCount (i + 1) digits)) ∧
    tests.2.testBit (i + 1) =
      (active.testBit (i + 1) && decide (planeCount (i + 1) digits < planeCount i digits)) := by
  induction digits with
  | nil => simp [adjacentComparisons, planeCount]
  | cons digit digits ih =>
    obtain ⟨he, hd⟩ := ih
    simp only [adjacentComparisons, forceNat_eq, Nat.testBit_or]
    simp only [Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_and, show 1 ≤ i + 1 by omega,
      decide_true, Bool.true_and, Nat.add_sub_cancel, he, hd, planeCount]
    exact compareDigits (active.testBit (i + 1)) (digit.testBit i) (digit.testBit (i + 1))
      (planeCount i digits) (planeCount (i + 1) digits)

/-- If the packed checker found no descending adjacent keys, the keys on
the active interval form a nondecreasing sequence. -/
theorem packedKeys_monotone (width active : Nat) (digits : List Nat)
    (all : ∀ i < width, active.testBit i = true)
    (ordered : (adjacentComparisons active digits).2 = 0) :
    ∀ i j : Fin width, i.val ≤ j.val → planeCount i.val digits ≤ planeCount j.val digits := by
  intro i j hij
  have step (k : Nat) (hk : k + 1 < width) : planeCount k digits ≤ planeCount (k + 1) digits := by
    have h := (adjacentComparisons_testBit active digits k).2
    rw [ordered, Nat.zero_testBit, all _ hk, Bool.true_and] at h
    exact Nat.le_of_not_gt (decide_eq_false_iff_not.mp h.symm)
  have allSteps (n : Nat) (hn : i.val + n < width) : planeCount i.val digits ≤ planeCount (i.val + n) digits := by
    induction n with
    | zero => rfl
    | succ n ih => exact (ih (by omega)).trans (step _ hn)
  have he : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  exact he ▸ allSteps (j.val - i.val) (he.symm ▸ j.isLt)

end Rubik.Network
