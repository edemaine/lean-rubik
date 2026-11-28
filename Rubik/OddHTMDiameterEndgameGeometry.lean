module

public import Rubik.OddHTMDiameterEndgame
public import Rubik.OddHTMDiameterOrbitGeometry
import Mathlib.Tactic

/-! The endgame symmetry acts on the free edges and preserves the solved pieces. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame

open WordCertificate
open DiameterOrbit (symmetry cornerMarks rotatedCornerFixed rotatedImage)

private def checkSymmetry (s : Fin 16) : Bool :=
  (List.finRange 16).all fun i =>
    ((symmetry s (stickerAt (edge i))).val == (stickerAt (edge (forward s i))).val) &&
    (((symmetry s)⁻¹ (stickerAt (edge i))).val == (stickerAt (edge (backward s i))).val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem symmetryChecked (s : Fin 16) : checkSymmetry s = true := by
  fin_cases s <;> decide +kernel

theorem forward_matches (s i : Fin 16) :
    symmetry s (stickerAt (edge i)) = stickerAt (edge (forward s i)) :=
  Subtype.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (symmetryChecked s) i (List.mem_finRange i))).1)

theorem backward_matches (s i : Fin 16) :
    (symmetry s)⁻¹ (stickerAt (edge i)) = stickerAt (edge (backward s i)) :=
  Subtype.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (symmetryChecked s) i (List.mem_finRange i))).2)

private def checkBelt (s : Fin 16) : Bool :=
  (List.finRange 4).all fun i =>
    DiameterOrbit.target s DiameterOrbit.pivots[(DiameterOrbit.source s i).val] ==
      DiameterOrbit.pivots[i.val]

private theorem beltChecked (s : Fin 16) : checkBelt s = true := by
  fin_cases s <;> decide +kernel

theorem rotatedFixed (w : List (Fin 18)) (s : Fin 16)
    (h : ∀ i ∈ fixedIndices, eval action (w.map turnAt) (stickerAt i) = stickerAt i)
    {i : Fin 54} (hi : i ∈ fixedIndices) :
    (symmetry s * eval action (w.map turnAt) * (symmetry s)⁻¹) (stickerAt i) = stickerAt i := by
  have split : fixedIndices = cornerMarks ++ (List.finRange 4).map DiameterOrbit.pivot := by
    decide +kernel
  rw [split, List.mem_append] at hi
  rcases hi with hc | he
  · exact rotatedCornerFixed w s (fun k hk => h k (split ▸ List.mem_append_left _ hk)) hc
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
    have hbase (j : Fin 4) : eval action (w.map turnAt) (stickerAt (DiameterOrbit.pivot j)) =
        stickerAt (DiameterOrbit.edge DiameterOrbit.pivots[j.val]) :=
      h _ (split ▸ List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j)))
    rw [rotatedImage w s _ hbase]
    exact congrArg (fun j => stickerAt (DiameterOrbit.edge j))
      (beq_iff_eq.mp (List.all_eq_true.mp (beltChecked s) k (List.mem_finRange k)))

end Rubik.Cube.Odd.HTM.DiameterEndgame
