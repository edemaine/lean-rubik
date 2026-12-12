module

public import Rubik.Slotnet61Layout
public import Rubik.Slotnet61PhysicalRouting
public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61LookaheadFrontStages
public import Rubik.Slotnet61LookaheadTailStages
public import Rubik.Slotnet61LookaheadSplitter
import Mathlib.Tactic

/-! Combine the two checked routing phases. The column turns cancel on
each side and the row words obey the original length limits. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem schedule_length : (frontStages ++ tailStages).length = 61 := by decide

def refinedStageAt (i : Fin 61) : OneTurnStage :=
  (frontStages ++ tailStages)[i.val]'(by rw [schedule_length]; exact i.isLt)

def refinedStages : List OneTurnStage := List.ofFn refinedStageAt

theorem refinedStages_length : refinedStages.length = 61 := List.length_ofFn

private theorem refinedStageAt_checked (i : Fin 61) :
    (refinedStageAt i).checkReference = true ∧ checkIdle (refinedStageAt i) = true ∧
      (refinedStageAt i).baseline.length ≤ 64 ∧ (refinedStageAt i).switch.length ≤ 52 := by
  have hall : (frontStages ++ tailStages).all stageCheck = true := by
    rw [List.all_append, frontStages_checked, tailStages_checked]
    rfl
  have hi : i.val < (frontStages ++ tailStages).length := by rw [schedule_length]; exact i.isLt
  have h := List.all_eq_true.mp hall (refinedStageAt i) (List.getElem_mem hi)
  simp only [stageCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem refinedStages_checked (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.checkReference = true := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact (refinedStageAt_checked i).1

private theorem refined_column_axis (t : OneTurnStage) (ht : t ∈ refinedStages) : t.column.1 = .z := by
  have h : refinedStages.all (fun s => decide (s.column.1 = .z)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

-- Column turns on each side cancel whenever their quarter turns sum to zero modulo four.
private theorem refined_steps (side : Bool) :
    ColumnSchedule.signedSteps side refinedStages % 4 = 0 := by
  cases side <;> decide +kernel

theorem refined_column_form (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.column = SlotnetColumnFrame.column t.column.2.1.2 t.column.2.2 := by
  have ha := refined_column_axis t ht
  have hd := refinedStages_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at hd
  have hdepth := beq_iff_eq.mp hd.1.1.1.1.1
  rcases hcol : t.column with ⟨axis, ⟨depth, side⟩, angle⟩
  simp only [hcol] at ha hdepth ⊢
  simp only [SlotnetColumnFrame.column, ha, hdepth]

private theorem refined_reference_idle (t : OneTurnStage) (h : checkIdle t = true) :
    eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
      eval permutation (batchWord (m := 2) [] [] t.switch) = 1 := by
  have reduced (word : List (Move 2)) (hw : (reduceSliceWord word).isEmpty = true) :
      eval permutation word = 1 := by
    rw [← eval_reduceSliceWord, List.isEmpty_iff.mp hw, eval_nil]
  simp only [checkIdle, Bool.and_eq_true] at h
  exact ⟨reduced _ h.1, reduced _ h.2⟩

def refinedSchedule : OneTurnSchedule where
  stages := refinedStages
  checked := by exact refinedStages_checked
  idle := fun t ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact refined_reference_idle _ (refinedStageAt_checked i).2.1
  cancelReference := by
    have h : refinedStages.map OneTurnStage.column =
        refinedStages.map (fun t => t.columnAt (m := 2) 2) := by
      apply List.map_congr_left
      intro t ht
      rw [OneTurnStage.columnAt, refined_column_axis t ht]
      exact refined_column_form t ht
    rw [h]
    exact ColumnSchedule.cancel_at refinedStages refined_column_axis refined_steps 2
  cancelOver := by
    intro _ cols hn
    exact ColumnSchedule.cancel_over refinedStages refined_column_axis refined_steps cols hn

theorem refinedStageAt_mem (i : Fin 61) : refinedStageAt i ∈ refinedStages :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Index of a stage in the refined physical schedule. -/
noncomputable def refinedStageNumber (t : OneTurnStage) : Fin 61 := by
  classical
  exact if ht : t ∈ refinedStages then Classical.choose (List.mem_ofFn.mp ht) else 0

theorem refinedStageAt_refinedStageNumber (t : OneTurnStage) (ht : t ∈ refinedStages) :
    refinedStageAt (refinedStageNumber t) = t := by
  classical
  unfold refinedStageNumber
  rw [dite_eq_left ht]
  exact Classical.choose_spec (List.mem_ofFn.mp ht)

private theorem refinedStages_nodup : refinedStages.Nodup := by
  apply List.Nodup.of_map (f := fun t : OneTurnStage =>
    (t.cyclesOff, t.cyclesOn, t.baseline.length, t.switch.length))
  decide +kernel

theorem refinedStageNumber_refinedStageAt (i : Fin 61) : refinedStageNumber (refinedStageAt i) = i := by
  have hi : Function.Injective refinedStageAt := List.nodup_ofFn.mp refinedStages_nodup
  exact hi (refinedStageAt_refinedStageNumber _ (refinedStageAt_mem i))

theorem map_refinedStageNumber : refinedStages.map refinedStageNumber = List.finRange 61 := by
  simp only [refinedStages, List.map_ofFn, Function.comp_def, refinedStageNumber_refinedStageAt]
  rfl

theorem refinedStage_limits (i : Fin 61) :
    (refinedStageAt i).baseline.length ≤ 64 ∧ (refinedStageAt i).switch.length ≤ 52 :=
  (refinedStageAt_checked i).2.2

def refinedOptions : List (SwapOptions 24) :=
  refinedSplit24 ++ (refinedFinish 0).map (liftOptions (Fin.castAdd 16)) ++
    ((refinedSplit16 ++ (refinedFinish 1).map (liftOptions (Fin.castAdd 8)) ++
      (refinedFinish 2).map (liftOptions (Fin.natAdd 8))).map (liftOptions (Fin.natAdd 8)))

theorem refinedStages_color :
    refinedStages.map (fun t b => colorOption t b) = colorStages refinedOptions := by
  apply colorStages_of_checked_options
  decide +kernel

theorem refined_route_eval (bits : List Bool) (hb : bits.length = 61) :
    eval id (refinedStages.map fun t => colorOption (C := Color) t
      (bits[(refinedStageNumber t).val]?.getD false)) = evalOptions (colorStages refinedOptions) bits := by
  have hword : (refinedStages.map fun t => colorOption (C := Color) t
      (bits[(refinedStageNumber t).val]?.getD false)) =
      (refinedStages.map (fun t b => colorOption (C := Color) t b)).zipWith (fun t b => t b) bits := by
    apply List.ext_getElem
    · simp [refinedStages_length, hb]
    · intro i hleft hright
      have hi : i < 61 := by simpa only [List.length_map, refinedStages_length] using hleft
      simp only [List.getElem_map, List.getElem_zipWith, refinedStages, List.getElem_ofFn,
        refinedStageNumber_refinedStageAt, Fin.val_mk]
      simp only [List.getElem?_eq_getElem (by rwa [hb]), Option.getD_some]
  rw [hword, refinedStages_color]
  rfl

end Rubik.Cube.Slotnet61.Lookahead
