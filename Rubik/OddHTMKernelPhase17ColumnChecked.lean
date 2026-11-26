module

public import Rubik.OddHTMRoutedPhase17ColumnLayer17
public import Rubik.OddHTMRoutedPhase17SeedReuse
public import Rubik.OddHTMKernelPhase17ColumnRepairs
public import Rubik.OddHTMKernelPhase17ColumnRoutes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def checkPhase17ColumnCoverage (b : Fin 8) : Bool :=
  (List.finRange 209).all fun j =>
    let c := (phase17ColumnRoute (phase18PathAt b j)).2.2
    (addPhase17SeedColumns phase17ColumnLayer17 c ||| rawColumnHoleMask (phase17RepairEdges phase17ColumnRepairs c))
      == rawFullColumns

private theorem phase17ColumnCoverage_checked (b : Fin 8) : checkPhase17ColumnCoverage b = true := by
  fin_cases b <;> decide +kernel

theorem phase17Ball_of_saved_columns : Phase17BallSound := by
  apply phase17Ball_of_raw_columns (addPhase17SeedColumns_sound phase17ColumnLayer17_sound)
    phase17ColumnRepairs_checked
    phase17ColumnRoutes_checked
  intro i
  let b : Fin 8 := ⟨i.val / 209, by have := i.isLt; omega⟩
  let j : Fin 209 := ⟨i.val % 209, Nat.mod_lt _ (by decide)⟩
  have h : i = phase18PathAt b j := Fin.ext (by
    change i.val = 209 * (i.val / 209) + i.val % 209
    omega)
  rw [h]
  exact beq_iff_eq.mp (List.all_eq_true.mp (phase17ColumnCoverage_checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
