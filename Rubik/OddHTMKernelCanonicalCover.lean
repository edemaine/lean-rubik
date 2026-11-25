module

public import Rubik.OddHTMKernelCover
public import Rubik.OddHTMSelectedCanonical
import Mathlib.Tactic

/-! The kernel-checked edge selection needs a solution bound only at the
least selected job in each axial orbit. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

theorem diameter_of_selected_canonical {k : Nat}
    (cost : CoverKey × TwistKey → Nat)
    (solve : ∀ w : List Turn, selected (jobKey w).1 = true →
      (∀ s ∈ axialSymmetries, selected (axialJobKey s (jobKey w).1 (jobKey w).2).1 = true →
        cost (jobKey w) ≤ cost (axialJobKey s (jobKey w).1 (jobKey w).2)) →
      SolvedBy k (eval action w)) : OuterDiameterLE k := by
  apply diameter_of_selected_reorientations
  intro w s hs covered
  obtain ⟨v, _, hword⟩ := word_conjugate (symmetries_inv hs) w
  rw [inv_inv] at hword
  have hsel : selected (jobKey v).1 = true := by
    change selected (wordEdgePattern v).coverKey = true
    rw [← reorientEdgePattern_word s hs w v hword]
    exact covered
  obtain ⟨a, ha, u, hu, hselected, hcanonical⟩ := exists_selected_job_minimum selected cost v hsel
  have solved := solvedBy_conjugate (List.mem_of_mem_filter ha) (solve u hselected hcanonical)
  rw [hu, show a * (a⁻¹ * eval action v * a) * a⁻¹ = eval action v by group, hword] at solved
  exact solved

/-- A two-turn entry into the subgroup can use any certified eighteen-turn subgroup bound. -/
theorem solvedBy_twenty_of_short_entry (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val)
    (w entry : List Turn) (hlen : entry.length ≤ 2)
    (enters : eval action entry * eval action w ∈ phaseStabilizer) : SolvedBy 20 (eval action w) := by
  have h : eval action entry * eval action w ∈ preservedPhase :=
    ⟨cubeGroup.mul_mem (word_mem_cubeGroup entry) (word_mem_cubeGroup w), enters⟩
  obtain ⟨rest, hrest, hsolve⟩ := phaseBound ⟨_, h⟩
  refine ⟨entry ++ rest, by rw [List.length_append]; omega, ?_⟩
  rw [eval_append, mul_assoc]
  exact hsolve

/-- Given the subgroup bound, the selected canonical certificates can omit
cosets already at phase-one depth at most two. -/
theorem diameter_twenty_of_deeper_selected_canonical
    (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val)
    (cost : CoverKey × TwistKey → Nat)
    (solve : ∀ w : List Turn, selected (jobKey w).1 = true →
      (∀ s ∈ axialSymmetries, selected (axialJobKey s (jobKey w).1 (jobKey w).2).1 = true →
        cost (jobKey w) ≤ cost (axialJobKey s (jobKey w).1 (jobKey w).2)) →
      (∀ entry : List Turn, entry.length ≤ 2 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter_of_selected_canonical cost
  intro w selected canonical
  by_cases h : ∃ entry : List Turn, entry.length ≤ 2 ∧ eval action entry * eval action w ∈ phaseStabilizer
  · obtain ⟨entry, length, enters⟩ := h
    exact solvedBy_twenty_of_short_entry phaseBound w entry length enters
  · exact solve w selected canonical (fun entry length enters => h ⟨entry, length, enters⟩)

end Rubik.Cube.Odd.HTM.KernelCover
