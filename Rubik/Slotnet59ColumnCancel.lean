module

public import Rubik.ColumnSchedule
import Mathlib.Tactic

/-! The column turns of slotnet59 cancel at any depth of the cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open ColumnSchedule

private theorem allColumns_z : stages.all (fun stage => decide (stage.column.1 = .z)) = true := by
  decide +kernel

private theorem signedSteps_multiple (sign : Bool) : signedSteps sign stages % 4 = 0 := by
  cases sign <;> decide +kernel

private theorem columnAxis (t : OneTurnStage) (ht : t ∈ stages) : t.column.1 = .z :=
  of_decide_eq_true (List.all_eq_true.mp allColumns_z t ht)

/-- Across all 59 stages, the plain turns of each column cancel at every sticker. -/
theorem columns_cancel_at {m : ℕ} (d : Fin (m + 1)) :
    eval permutation (stages.map (fun t => t.columnAt d)) = 1 :=
  cancel_at stages columnAxis signedSteps_multiple d

/-- A strip of uncompensated columns has identity action over all 59 stages. -/
theorem columns_cancel_over {m : ℕ} (cols : List (Fin (m + 1))) (hn : cols.Nodup) :
    eval permutation (stages.flatMap fun t => cols.map t.columnAt) = 1 :=
  cancel_over stages columnAxis signedSteps_multiple cols hn

end Rubik.Cube.Slotnet59
