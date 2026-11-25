module

public import Rubik.OddHTMRoutedPhaseCornerCover
public import Rubik.OddHTMRoutedPhaseTraceFifteen
import Rubik.OddHTMSymmetry
import Mathlib.Tactic

/-! The full corner-zero row and the resulting nearby phase-two coverage. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

theorem cornerZero_row_sound : RowSound 15 0 physicalBits := by
  have hb : fifteenthLayer 0 = physicalBits := by decide +kernel
  exact hb ▸ fifteenthLayer_sound 0

theorem cornerZero_solvedBy_fifteen (g : preservedPhase)
    (h : (PairedPhaseTwo.coords g).1 = 0) : SolvedBy 15 g.val := by
  have hi : SolvedBy 15 g.val⁻¹ := by
    simpa only [one_mul] using (cornerZero_row_sound g h
      (physicalBits_marked (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2)).2
  simpa only [inv_inv] using solvedBy_inverse hi

theorem cornerZeroNeighbors_count : cornerZeroNeighbors.toFinset.card = 78 := by
  decide +kernel

theorem nearCornerZero_solvedBy_seventeen (g : preservedPhase)
    (h : (PairedPhaseTwo.coords g).1 ∈ cornerZeroNeighbors) : SolvedBy 17 g.val :=
  cornerZeroNeighbors_solvedBy_seventeen cornerZero_row_sound g h

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
