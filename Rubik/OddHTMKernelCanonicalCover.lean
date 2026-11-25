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

end Rubik.Cube.Odd.HTM.KernelCover
