module

public import Rubik.OddHTMSymmetry
public import Rubik.OddHTMVerify
import Mathlib.Tactic

/-! A shorter coset bound can be reused after appending turns to its representative. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem solvedBy_of_coset_extension {base suffix : List Turn} {budget : Nat}
    (solve : ∀ p ∈ cubeGroup, phaseOne p = phaseOne (eval action base) → SolvedBy budget p)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action (base ++ suffix))) :
    SolvedBy (budget + suffix.length) g := by
  let p := (eval action suffix)⁻¹ * g
  have hp : p ∈ cubeGroup := mul_mem (inv_mem (word_mem_cubeGroup suffix)) reachable
  have hc : phaseOne p = phaseOne (eval action base) := by
    have h := phaseOne_eq_iff.mp phase
    rw [eval_append, mul_inv_rev, mul_assoc] at h
    exact phaseOne_eq_iff.mpr h
  obtain ⟨w, hw, hwg⟩ := solve p hp hc
  refine ⟨undo inverseTurn suffix ++ w, ?_, ?_⟩
  · rw [List.length_append, undo_length, Nat.add_comm suffix.length]
    exact Nat.add_le_add_right hw _
  · rw [eval_append, eval_undo action inverseTurn inverseTurn_action, mul_assoc]
    exact hwg

end Rubik.Cube.Odd.HTM
