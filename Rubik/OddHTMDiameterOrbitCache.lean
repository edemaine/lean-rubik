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

theorem choice_of_checkRow {i : LeftIndex} {j : RightIndex} {row : Row}
    (h : checkRow i row = true) :
    lengthOf (leftRecord i) + lengthOf (rightRecord j) ≤ 17 ∨
      (∃ reply, checkReply (leftRecord i) (rightRecord j) reply = true) ∨
      (∃ route, checkRoute (leftRecord i) (rightRecord j) route = true) := by
  have hc := List.all_eq_true.mp h j (List.mem_finRange j)
  simp only [checkCase] at hc
  split at hc
  · exact Or.inl ‹_›
  · split at hc
    · right
      left
      generalize heq : ((row.replies.find? fun r => r.1 == j.val).map Prod.snd) = found at hc
      cases found with
      | none => simp at hc
      | some reply =>
        exact ⟨reply, hc⟩
    · exact Or.inr (Or.inr ⟨_, hc⟩)

end Rubik.Cube.Odd.HTM.DiameterOrbit
