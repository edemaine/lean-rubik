module

public import Rubik.Slotnet61Layout
public import Rubik.Slotnet61PhysicalRouting
public import Rubik.Slotnet61Plan
public import Rubik.Slotnet61LookaheadSplitter
import Mathlib.Tactic

/-! Realize the refined splitter and eight-wire finishers. The original
column turns and word-length limits continue to hold. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def refined24 : OneTurnStage :=
  { (physicalStages[24]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "D 2R2 D' U L D 2F' D' L' U' D 2F' D' L 2D2 L' 2B2 U' L' 2B2 L U R' 2B R U2 2L U 2L2 U R2 2U' R2 D 2R2 D' R2 B' 2U' B R2"
    switch := appendixWord "R2 B' 2U B R2 D 2R2 D' R2 2U R2 U' 2L2 U' 2L' U2 R' 2B' R' 2U R2 U' 2B U R2 B' 2U B R2 D 2R2 D' R' 2B2 R"
    cyclesOff := [[1, 2, 4, 3]]
    cyclesOn := [[1, 6, 3, 2]] }

def refined25 : OneTurnStage :=
  { (physicalStages[25]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "L 2U' L2 2U L2 2U' L' R 2B' R' 2F U' L' D' 2F' D L U L' 2F' L 2B U 2B' U' L2 2U2 L' 2B2 L'"
    switch := appendixWord "L 2B2 L 2U2 L2 U 2B U' 2B' L' 2F L2 2B' L' U 2B U' R D 2B' D' R' L' 2F' L 2B U 2B' U'"
    cyclesOff := [[3, 7, 4, 6]]
    cyclesOn := [[0, 3, 4, 1]] }

def refined31 : OneTurnStage :=
  { (physicalStages[31]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "R B 2U' B' R' D2 2R' D2 U' B2 2L' B2 U' F B 2L' B' F' U2 R B' 2U' B R 2U' R2 U2 2L U2 D 2F' D' U2 2L U2 L2 B' 2D' B L2 2B L' F2 2D' F2 D' 2B D L U' 2B' U L' 2B' L"
    switch := appendixWord "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B R L' 2B' L R2 2U R2 U' 2B U R' 2B R L' 2B L"
    cyclesOff := [[11, 18, 19, 20]]
    cyclesOn := [[8, 10, 15, 16]] }

def refined32 : OneTurnStage :=
  { (physicalStages[32]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "U' F' 2L F 2L U R' 2B R B D2 2R D2 B' F2 R2 2U R2 F2 R D 2F' D' R' 2F R' 2U' R D2 2R 2B2 D2 R' 2B R U' 2L2 U R2 2U' R2 L' 2B2 L"
    switch := appendixWord "R2 2U R2 U' 2B U 2B R' 2U R U2 F' B' 2L' B F 2L U2 D 2F D' L 2F' L' U' 2L2 U L' D' 2B D L R' 2B R"
    cyclesOff := [[8, 20, 19, 11]]
    cyclesOn := [[8, 18, 17, 21]] }

def refined40 : OneTurnStage :=
  { (physicalStages[40]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "2B2 U2 B' 2R B U2 R2 B' 2D B R2 U 2R2 U' L2 2U' L2 2B2 U2 B' 2R B U2 R2 B' 2D B R' 2B2 R' L2 2U L2 U 2R2 U'"
    switch := appendixWord "U 2R2 U' L2 2U' L2 R 2B2 R B' 2D' B R2 U2 B' 2R' B U2 2B2 L2 2U L2 U 2R2 2B' U'"
    cyclesOff := [[10, 17, 16, 13]]
    cyclesOn := [[11, 17, 16, 14]] }

def refined43 : OneTurnStage :=
  { (physicalStages[43]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "R2 B' 2U B R2 D 2R2 D' R2 B' 2U B R2 D 2R2 D' R' 2B R D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R2 2B' R"
    switch := appendixWord "R' 2B R U2 2L' U2 R' 2B' R D 2F' D 2R' D2 F2 R' 2U' R F2 2B' R' 2U R 2B U' 2L U L D 2F D' L2 2B L"
    cyclesOff := [[16, 18, 23, 21]]
    cyclesOn := [[9, 21, 20, 16]] }

def refined44 : OneTurnStage :=
  { (physicalStages[44]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "L' F2 2D F2 L 2B' L2 B' 2D B L2 U2 2L' U2 D 2F D' R' 2B' R U' 2B' U R2 2U' R 2B2 R L' 2B' L"
    switch := appendixWord "L D 2F' D' L 2F2 L2 R2 B 2U' B' R2 2B' L' F 2D2 F' L D2 2R' D2 U' 2L2 U R2 2U' R 2B' R"
    cyclesOff := [[11, 12, 23, 14]]
    cyclesOn := [[11, 15, 12, 19]] }

def refined45 : OneTurnStage :=
  { (physicalStages[45]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "D2 2B2 2R' D2 R' 2U R 2F' R D 2F D' R2 2B R L' 2B' D' 2B' D L U' 2L2 U R' 2B' R"
    switch := appendixWord "L' D' 2B' D L U' 2L2 U L' 2B' L R' 2B R"
    cyclesOff := [[12, 16, 15, 14]]
    cyclesOn := [[15, 21, 16, 23]] }

def refined46 : OneTurnStage :=
  { (physicalStages[46]'(by rw [physicalStages_length]; decide)) with
    baseline := appendixWord "L R' 2U R L' 2B2 U B 2R2 B' U' R' 2D R U' 2F' U L 2B' L' U 2R2 U' L2 2U' L2 D2 2L2 D2 L D 2B2 D' L'"
    switch := appendixWord "U 2B' U' L2 2U L2 R 2B R' L 2B L' R 2B' R'"
    cyclesOff := [[10, 22, 23, 14]]
    cyclesOn := [[10, 17, 13, 23]] }

def refined54 : OneTurnStage :=
  { (physicalStages[54]'(by rw [physicalStages_length]; decide)) with
    switch := appendixWord "L 2B R' 2U R L' 2B2 U B 2R2 B' U' R' 2D R U' 2F' U"
    cyclesOn := [[17, 22, 19, 18]] }

/-- Reuse the original physical schedule away from the listed positions. -/
def replacements : List (Nat × OneTurnStage) :=
  [(24, refined24),
   (25, refined25),
   (31, refined31),
   (32, refined32),
   (40, refined40),
   (43, refined43),
   (44, refined44),
   (45, refined45),
   (46, refined46),
   (54, refined54)]

def refinedStageAt (i : Fin 61) : OneTurnStage :=
  ((replacements.find? (fun r => r.1 == i.val)).map Prod.snd).getD (Slotnet61.stageAt i)

def refinedStages : List OneTurnStage := List.ofFn refinedStageAt

theorem refinedStages_length : refinedStages.length = 61 := List.length_ofFn

private theorem refinedStageAt_property (P : OneTurnStage → Prop)
    (hold : ∀ i, P (Slotnet61.stageAt i))
    (hnew : ∀ r ∈ replacements, P r.2) (i : Fin 61) :
    P (refinedStageAt i) := by
  unfold refinedStageAt
  cases h : replacements.find? (fun r => r.1 == i.val) with
  | none => exact hold i
  | some r => exact hnew r (List.mem_of_find?_eq_some h)

private theorem replacementChecks :
    replacements.all (fun r => r.2.checkReference) = true := by
  -- Keep each permutation check separate to bound the kernel's working set.
  simp only [replacements, List.all_cons, OneTurnStage.checkReference, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem replacementIdle :
    replacements.all (fun r => checkIdle r.2) = true := by decide +kernel

private theorem refinedStages_checked (t : OneTurnStage) (ht : t ∈ refinedStages) :
    t.checkReference = true := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact refinedStageAt_property (fun t => t.checkReference = true)
    (fun i => physicalStages_checked _ (stageAt_mem i)) (List.all_eq_true.mp replacementChecks) i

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
      (fun r hr => refined_reference_idle _ (List.all_eq_true.mp replacementIdle r hr)) i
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

private theorem replacementLimits :
    replacements.all (fun r => decide (r.2.baseline.length ≤ 64 ∧ r.2.switch.length ≤ 52)) = true := by
  decide +kernel

theorem refinedStage_limits (i : Fin 61) :
    (refinedStageAt i).baseline.length ≤ 64 ∧ (refinedStageAt i).switch.length ≤ 52 :=
  refinedStageAt_property (fun t => t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)
    stageWord_limits (fun r hr => of_decide_eq_true (List.all_eq_true.mp replacementLimits r hr)) i

def refinedOptions : List (SwapOptions 24) :=
  split24 ++ (refinedFinish 0).map (liftOptions (Fin.castAdd 16)) ++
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
