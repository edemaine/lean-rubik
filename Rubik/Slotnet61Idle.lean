module

public import Rubik.Slotnet61Physical
public import Rubik.SliceWordReduce
public import Rubik.ColumnSchedule
public import Rubik.SlotnetColumnFrame

/-! Away from the row set, the outer letters of each row state cancel.
Reducing the turn words suffices to check this. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def checkIdle (t : OneTurnStage) : Bool :=
  (reduceSliceWord (batchWord (m := 2) [] [] t.baseline)).isEmpty &&
    (reduceSliceWord (batchWord (m := 2) [] [] t.switch)).isEmpty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem idleChecked : physicalStages.all checkIdle = true := by decide +kernel

private theorem eq_one_of_reduced_empty (word : List (Move 2))
    (h : (reduceSliceWord word).isEmpty = true) : eval permutation word = 1 := by
  rw [← eval_reduceSliceWord, List.isEmpty_iff.mp h, eval_nil]

theorem physical_reference_idle (t : OneTurnStage) (ht : t ∈ physicalStages) :
    eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
      eval permutation (batchWord (m := 2) [] [] t.switch) = 1 := by
  have h := List.all_eq_true.mp idleChecked t ht
  simp only [checkIdle, Bool.and_eq_true] at h
  exact ⟨eq_one_of_reduced_empty _ h.1, eq_one_of_reduced_empty _ h.2⟩

private theorem physical_axes_checked :
    physicalStages.all (fun stage => decide (stage.column.1 = .z)) = true := by
  decide +kernel

theorem physical_column_axis (t : OneTurnStage) (ht : t ∈ physicalStages) : t.column.1 = .z :=
  of_decide_eq_true (List.all_eq_true.mp physical_axes_checked t ht)

theorem physical_column_form (t : OneTurnStage) (ht : t ∈ physicalStages) :
    t.column = SlotnetColumnFrame.column t.column.2.1.2 t.column.2.2 := by
  have ha := physical_column_axis t ht
  have hd := physicalStages_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at hd
  have hdepth := beq_iff_eq.mp hd.1.1.1.1.1
  rcases hcol : t.column with ⟨axis, ⟨depth, side⟩, angle⟩
  simp only [hcol] at ha hdepth ⊢
  simp only [SlotnetColumnFrame.column, ha, hdepth]

private theorem physical_signed_steps (side : Bool) :
    ColumnSchedule.signedSteps side physicalStages % 4 = 0 := by
  cases side <;> decide +kernel

/-- The full schedule also cancels when the same stages are run on
arbitrary disjoint column slices. -/
theorem physical_columns_cancel_over {m : ℕ} (cols : List (Fin (m + 1))) (hn : cols.Nodup) :
    eval permutation (physicalStages.flatMap fun t => cols.map t.columnAt) = 1 :=
  ColumnSchedule.cancel_over physicalStages physical_column_axis physical_signed_steps cols hn

end Rubik.Cube.Slotnet61
