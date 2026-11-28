module

public import Rubik.OddHTMDiameterOrbit
import Mathlib.Tactic

/-! Validate the cached projections and recover a checked word or route
from a covered entry of the two pair tables. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit

open DiameterJoint (Reply pairImage)

private theorem left_of_check {i : LeftIndex} (h : checkLeft i = true) :
    lengthOf (leftRecord i) = (leftEntry i).turnCount ∧
    ∀ j, edge (leftImage (leftRecord i) j) = pairImage (leftEntry i) (edge j) := by
  simp only [checkLeft, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun j => h.2 j (List.mem_finRange j)⟩

private theorem right_of_check {i : RightIndex} (h : checkRight i = true) :
    lengthOf (rightRecord i) = (rightEntry i).turnCount ∧
    ∀ j, edge (rightImage (rightRecord i) j) = pairImage (rightEntry i) (rightPivot j) := by
  simp only [checkRight, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun j => h.2 j (List.mem_finRange j)⟩

theorem projection_of_checks {i : LeftIndex} {j : RightIndex}
    (ha : checkLeft i = true) (hb : checkRight j = true)
    (hfix : ∀ k ∈ ([3, 5] : List (Fin 54)), pairImage (rightEntry j) k = k)
    (k : Fin 4) :
    edge (projection (leftRecord i) (rightRecord j) k) =
      pairImage (leftEntry i) (pairImage (rightEntry j) (pivot k)) := by
  have hleft := (left_of_check ha).2
  have hright := (right_of_check hb).2
  have h0 := hfix 3 (by simp)
  have h1 := hfix 5 (by simp)
  fin_cases k
  · change edge (leftImage (leftRecord i) _) = pairImage (leftEntry i) (pairImage (rightEntry j) 3)
    rw [h0, hleft]
    rfl
  · change edge (leftImage (leftRecord i) _) = pairImage (leftEntry i) (pairImage (rightEntry j) 5)
    rw [h1, hleft]
    rfl
  · change edge (leftImage (leftRecord i) (rightImage (rightRecord j) 0)) =
      pairImage (leftEntry i) (pairImage (rightEntry j) (rightPivot 0))
    rw [hleft, hright]
  · change edge (leftImage (leftRecord i) (rightImage (rightRecord j) 1)) =
      pairImage (leftEntry i) (pairImage (rightEntry j) (rightPivot 1))
    rw [hleft, hright]

theorem length_of_checks {i : LeftIndex} {j : RightIndex}
    (ha : checkLeft i = true) (hb : checkRight j = true) :
    lengthOf (leftRecord i) + lengthOf (rightRecord j) =
      (leftEntry i).turnCount + (rightEntry j).turnCount :=
  congrArg₂ (· + ·) (left_of_check ha).1 (right_of_check hb).1

theorem choice_of_checkRow {i : LeftIndex} {j : RightIndex} {row : Nat}
    (h : checkRow i row = true) :
    lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 15 ∨
      ∃ route, checkProjection (leftRecord i) (rightRecord j) route = true ∧
        (lengthOf (leftRecord route.left) + lengthOf (rightRecord route.right) ≤ 15 ∨
          ∃ d : DirectIndex, directLeft d = route.left ∧ directRight d = route.right) := by
  have hc := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [checkCase] at hc
  split at hc
  · exact Or.inl ‹_›
  · split at hc
    · contradiction
    · split at hc
      · simp only [checkRoute, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact Or.inr ⟨_, hc.2, Or.inl hc.1⟩
      · exact Or.inr ⟨_, hc, Or.inr ⟨directIndex (field row 22 j.val), rfl, rfl⟩⟩

end Rubik.Cube.Odd.HTM.DiameterOrbit
