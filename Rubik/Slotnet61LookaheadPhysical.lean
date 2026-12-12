module

public import Rubik.Slotnet61Layout
public import Rubik.Slotnet61PhysicalRouting
public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61LookaheadSplitter
import Mathlib.Tactic

/-! Realize the refined splitter and final eight-wire finisher. The original
column turns and word-length limits continue to hold. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def refined40 : OneTurnStage :=
  { (physicalStages[40]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "2B2 U2 B' 2R B U2 R2 B' 2D B R2 U 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B2 R' L2 2U L2 U 2R2 U'"
    switch := appendixWord "U 2R2 U' L2 2U' L2 R 2B2 R B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U 2R2 2B' U'"
    cyclesOff := [[10, 17, 16, 13]]
    cyclesOn := [[11, 17, 16, 14]] }

private theorem refined40_reference : refined40.checkReference = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
private theorem refined40_idle : checkIdle refined40 = true := by decide +kernel

def refined43 : OneTurnStage :=
  { (physicalStages[43]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "R2 B' 2U B R2 D 2R2 D' R2 B' 2U B R2 D 2R2 D' R' 2B R D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R2 2B' R"
    switch := appendixWord "R' 2B R2 D 2F' D' R' 2F R' 2U' R D2 2R 2B2 D2 R' 2B' R D 2R2 D' R2 B' 2U' B R2 L' D' 2B' D L U' 2L2 U"
    cyclesOff := [[16, 18, 23, 21]]
    cyclesOn := [[9, 18, 21, 20]] }

private theorem refined43_reference : refined43.checkReference = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
private theorem refined43_idle : checkIdle refined43 = true := by decide +kernel

def refined44 : OneTurnStage :=
  { (physicalStages[44]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D'"
    switch := appendixWord "L D 2F' D' L' R' 2B' R L2 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 L' 2B L"
    cyclesOff := [[8, 11, 12, 16]]
    cyclesOn := [[11, 15, 12, 19]] }

private theorem refined44_reference : refined44.checkReference = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
private theorem refined44_idle : checkIdle refined44 = true := by decide +kernel

def refined45 : OneTurnStage :=
  { (physicalStages[45]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R2 2B R U2 2L U2 L D 2F D' L' U2 2L' U2 R' 2B' R"
    switch := appendixWord "L' D' 2B' D L U' 2L2 U L D 2F' D' L2 2B' L R' 2B R"
    cyclesOff := [[8, 15, 12, 16]]
    cyclesOn := [[15, 21, 16, 23]] }

private theorem refined45_reference : refined45.checkReference = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
private theorem refined45_idle : checkIdle refined45 = true := by decide +kernel

def refined54 : OneTurnStage :=
  { (physicalStages[54]'(by rw [physicalStages_length]; decide)) with
    switch := appendixWord "L 2B R' 2U R L' 2B2 U B 2R2 B' U' R' 2D R U' 2F' U"
    cyclesOn := [[17, 22, 19, 18]] }

private theorem refined54_reference : refined54.checkReference = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> decide +kernel
private theorem refined54_idle : checkIdle refined54 = true := by decide +kernel

def refinedStageAt (i : Fin 61) : OneTurnStage :=
  if i = 40 then refined40 else if i = 43 then refined43 else
    if i = 44 then refined44 else if i = 45 then refined45 else
    if i = 54 then refined54 else Slotnet61.stageAt i

def refinedStages : List OneTurnStage := List.ofFn refinedStageAt

theorem refinedStages_length : refinedStages.length = 61 := List.length_ofFn

private theorem refinedStageAt_property (P : OneTurnStage → Prop)
    (hold : ∀ i, P (Slotnet61.stageAt i))
    (h40 : P refined40) (h43 : P refined43) (h44 : P refined44)
    (h45 : P refined45) (h54 : P refined54) (i : Fin 61) :
    P (refinedStageAt i) := by
  unfold refinedStageAt
  split
  · exact h40
  split
  · exact h43
  split
  · exact h44
  split
  · exact h45
  split
  · exact h54
  · exact hold i

private theorem refinedStages_checked (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.checkReference = true := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact refinedStageAt_property (fun t => t.checkReference = true) (fun i => physicalStages_checked _ (stageAt_mem i))
    refined40_reference refined43_reference refined44_reference refined45_reference refined54_reference i

private theorem refinedColumns :
    refinedStages.map OneTurnStage.column = physicalStages.map OneTurnStage.column := by
  decide +kernel

private theorem refined_column_axis (t : OneTurnStage) (ht : t ∈ refinedStages) : t.column.1 = .z := by
  have h : t.column ∈ refinedStages.map OneTurnStage.column := List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [refinedColumns] at h
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h
  rw [← he]
  exact physical_column_axis a ha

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
    exact refinedStageAt_property (fun t =>
      eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
        eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
      (fun i => physical_reference_idle _ (stageAt_mem i))
      (refined_reference_idle _ refined40_idle) (refined_reference_idle _ refined43_idle)
      (refined_reference_idle _ refined44_idle) (refined_reference_idle _ refined45_idle)
      (refined_reference_idle _ refined54_idle) i
  cancelReference := by rw [refinedColumns]; exact physical_columns_cancel
  cancelOver := by
    intro _ cols hn
    exact ColumnSchedule.cancel_over refinedStages refined_column_axis
      (by intro side; cases side <;> decide +kernel) cols hn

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
  refinedStageAt_property (fun t => t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52) stageWord_limits
    (by decide) (by decide) (by decide) (by decide) (by decide) i

def refinedOptions : List (SwapOptions 24) :=
  split24 ++ (finish 0).map (liftOptions (Fin.castAdd 16)) ++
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
