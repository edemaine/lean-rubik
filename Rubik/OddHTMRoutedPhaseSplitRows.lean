module

public import Rubik.OddHTMRoutedPhaseColumns
public import Rubik.OddHTMRoutedPhaseDelta
public import Rubik.OddHTMRoutedPhaseSelectedLanes
import Mathlib.Tactic

/-! A shared column can inherit another shared column or be rebuilt from individual lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

abbrev SplitPhaseRow := Nat × SavedLanes

def SplitPhaseRow.asLanes (row : SplitPhaseRow) : SavedLanes :=
  mergeSavedLanes (Vector.replicate 24 row.1) row.2

def SplitPhaseRow.Sound (radius : Nat) (corner : Fin 40320) (row : SplitPhaseRow) : Prop :=
  RowSound radius corner (packColumnBits row.1) ∧ RowSound radius corner (packSavedLanes row.asLanes)

theorem SplitPhaseRow.Sound.zero (radius : Nat) (corner : Fin 40320) :
    SplitPhaseRow.Sound radius corner (0, Vector.replicate 24 0) := by
  have columns : packColumnBits 0 = 0 := by decide +kernel
  have lanes : packSavedLanes (SplitPhaseRow.asLanes (0, Vector.replicate 24 0)) = 0 := by
    decide +kernel
  exact ⟨columns.symm ▸ RowSound.zero _ _, lanes.symm ▸ RowSound.zero _ _⟩

private theorem rebuiltColumnSubset (bits : Nat) (extra : SavedLanes) :
    checkColumnSubset bits (SplitPhaseRow.asLanes (bits, extra)) = true := by
  apply List.all_eq_true.mpr
  intro m _
  simp only [SplitPhaseRow.asLanes, savedLane, mergeSavedLanes, Vector.getElem_ofFn,
    Vector.getElem_replicate]
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro e
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_or]
  cases decide (e < 20160) <;> cases bits.testBit e <;> rfl

private theorem combineSharedColumns (first second : Nat) (extra : SavedLanes) :
    mergeSavedLanes (Vector.replicate 24 first) (SplitPhaseRow.asLanes (second, extra)) =
      SplitPhaseRow.asLanes (first ||| second, extra) := by
  apply Vector.ext
  intro k hk
  simp only [mergeSavedLanes, SplitPhaseRow.asLanes, Vector.getElem_ofFn, Vector.getElem_replicate,
    Nat.or_assoc]

structure SavedSplitRow where
  corner : Fin 40320
  inherited : Nat
  rebuilt : Nat
  extra : SavedLanes
  columnSteps : List (Fin 10 × Fin 40320)
  laneSteps : List (Fin 10 × Fin 40320)
  laneMask : Nat

def SavedSplitRow.view (row : SavedSplitRow) : SplitPhaseRow :=
  (row.inherited ||| row.rebuilt, row.extra)

def SavedSplitRow.columnRow (row : SavedSplitRow) : SavedColumnRow :=
  ⟨row.corner, row.inherited, row.columnSteps⟩

def SavedSplitRow.laneRow (row : SavedSplitRow) : SavedLaneRow :=
  ⟨row.corner, SplitPhaseRow.asLanes (row.rebuilt, row.extra), row.laneSteps⟩

def SavedSplitRow.check (row : SavedSplitRow) (prior : Fin 40320 → SplitPhaseRow) : Bool :=
  row.columnRow.check (fun c => (prior c).1) &&
    row.laneRow.checkSelected row.laneMask (fun c => (prior c).asLanes)

theorem SavedSplitRow.sound {radius : Nat} {row : SavedSplitRow} {prior : Fin 40320 → SplitPhaseRow}
    (proved : ∀ c, (prior c).Sound radius c) (checked : row.check prior = true) :
    row.view.Sound (radius + 1) row.corner := by
  obtain ⟨columnCheck, laneCheck⟩ := Bool.and_eq_true_iff.mp checked
  have direct := SavedColumnRow.sound (fun c => (proved c).1) columnCheck
  have lane := SavedLaneRow.check_of_selected laneCheck
  rw [SavedLaneRow.check_eq] at lane
  have expanded : RowSound (radius + 1) row.corner
      (packSavedLanes (SplitPhaseRow.asLanes (row.rebuilt, row.extra))) :=
    IndexedRow.sound (fun c => (proved c).2) lane
  have rebuilt := expanded.column_subset (rebuiltColumnSubset row.rebuilt row.extra)
  refine ⟨?_, ?_⟩
  · have merged := direct.merge_lanes rebuilt
    have same : mergeSavedLanes (Vector.replicate 24 row.inherited) (Vector.replicate 24 row.rebuilt) =
        Vector.replicate 24 (row.inherited ||| row.rebuilt) := by
      apply Vector.ext
      intro k hk
      simp only [mergeSavedLanes, Vector.getElem_ofFn, Vector.getElem_replicate]
    change RowSound _ _ (packSavedLanes (Vector.replicate 24 (row.inherited ||| row.rebuilt)))
    simpa only [SavedSplitRow.columnRow, same] using merged
  · have merged := direct.merge_lanes expanded
    simpa only [SavedSplitRow.columnRow, SavedSplitRow.view, combineSharedColumns] using merged

def savedSplitLayer (rows : List SavedSplitRow) (c : Fin 40320) : SplitPhaseRow :=
  ((rows.find? fun r => r.corner == c).map SavedSplitRow.view).getD (0, Vector.replicate 24 0)

theorem savedSplitLayer_sound {radius : Nat} {rows : List SavedSplitRow} {prior : Fin 40320 → SplitPhaseRow}
    (proved : ∀ c, (prior c).Sound radius c) (checked : rows.all (fun row => row.check prior) = true)
    (c : Fin 40320) : (savedSplitLayer rows c).Sound (radius + 1) c := by
  unfold savedSplitLayer
  cases found : rows.find? (fun r => r.corner == c) with
  | none => exact SplitPhaseRow.Sound.zero _ _
  | some row =>
    have used := List.mem_of_find?_eq_some found
    have corner := beq_iff_eq.mp (List.find?_some (p := fun r : SavedSplitRow => r.corner == c) found)
    exact corner ▸ SavedSplitRow.sound proved (List.all_eq_true.mp checked row used)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
