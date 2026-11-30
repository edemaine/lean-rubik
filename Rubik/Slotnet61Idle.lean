module

public import Rubik.Slotnet61Physical
public import Rubik.SliceWordReduce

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

end Rubik.Cube.Slotnet61
