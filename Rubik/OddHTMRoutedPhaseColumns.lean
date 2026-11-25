module

public import Rubik.OddHTMKernelCosetColumns
import Mathlib.Tactic

/-! Replay a full edge column through one subgroup move for all middle-edge lanes at once. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

private theorem gatherSavedLane_columns (m : Fin 24) (prior : Nat) (sources : List (RowPull × Nat)) :
    gatherSavedLane m (Vector.replicate 24 prior)
      (sources.map fun (pull, bits) => (pull, Vector.replicate 24 bits)) =
      (prior % 2 ^ 20160) ||| columnUnion sources := by
  unfold gatherSavedLane
  simp only [List.foldl_map, savedLane, Vector.getElem_replicate]
  generalize prior % 2 ^ 20160 = acc
  induction sources generalizing acc with
  | nil => simp [columnUnion]
  | cons next rest ih =>
    rcases next with ⟨pull, bits⟩
    simp only [List.foldl_cons, Function.comp_apply, ih, columnUnion, RowPull.moveColumns, Nat.or_assoc]

structure SavedColumnRow where
  corner : Fin 40320
  columns : Nat
  predecessors : List (Fin 10 × Fin 40320)

def SavedColumnRow.asLaneRow (row : SavedColumnRow) : SavedLaneRow :=
  ⟨row.corner, Vector.replicate 24 row.columns, row.predecessors⟩

def SavedColumnRow.sources (row : SavedColumnRow) (prior : Fin 40320 → Nat) : List (RowPull × Nat) :=
  row.predecessors.map fun (t, c) => (recordedMoves[t.val].pull, prior c)

def SavedColumnRow.check (row : SavedColumnRow) (prior : Fin 40320 → Nat) : Bool :=
  let want := row.columns % 2 ^ 20160
  row.asLaneRow.asIndexed.checkPredecessors &&
    ((want &&& ((prior row.corner % 2 ^ 20160) ||| columnUnion (row.sources prior))) == want)

theorem SavedColumnRow.check_lanes {row : SavedColumnRow} {prior : Fin 40320 → Nat}
    (checked : row.check prior = true) :
    row.asLaneRow.check (fun c => Vector.replicate 24 (prior c)) = true := by
  obtain ⟨moves, columns⟩ := Bool.and_eq_true_iff.mp checked
  apply Bool.and_eq_true_iff.mpr
  refine ⟨moves, List.all_eq_true.mpr ?_⟩
  intro m _
  let want := row.columns % 2 ^ 20160
  change (if savedLane (Vector.replicate 24 row.columns) m = 0 then true else
    (savedLane (Vector.replicate 24 row.columns) m &&&
      gatherSavedLane m (Vector.replicate 24 (prior row.corner))
        (row.predecessors.map fun (t,c) => (recordedMoves[t.val].pull, Vector.replicate 24 (prior c)))) ==
      savedLane (Vector.replicate 24 row.columns) m) = true
  have gather :
      gatherSavedLane m (Vector.replicate 24 (prior row.corner))
        (row.predecessors.map fun (t,c) => (recordedMoves[t.val].pull, Vector.replicate 24 (prior c))) =
        (prior row.corner % 2 ^ 20160) ||| columnUnion (row.sources prior) := by
    rw [← gatherSavedLane_columns]
    simp only [SavedColumnRow.sources, List.map_map, Function.comp_def]
    rfl
  simp only [savedLane, Vector.getElem_replicate]
  split
  · rfl
  · rw [gather]
    exact columns

theorem SavedColumnRow.sound {radius : Nat} {row : SavedColumnRow} {prior : Fin 40320 → Nat}
    (proved : ∀ c, RowSound radius c (packColumnBits (prior c))) (checked : row.check prior = true) :
    RowSound (radius + 1) row.corner (packColumnBits row.columns) := by
  have lanes := row.check_lanes checked
  rw [SavedLaneRow.check_eq] at lanes
  exact IndexedRow.sound proved lanes

def savedColumnLayer (rows : List SavedColumnRow) (corner : Fin 40320) : Nat :=
  ((rows.find? fun r => r.corner == corner).map SavedColumnRow.columns).getD 0

theorem savedColumnLayer_sound {radius : Nat} {rows : List SavedColumnRow} {prior : Fin 40320 → Nat}
    (proved : ∀ c, RowSound radius c (packColumnBits (prior c)))
    (checked : rows.all (fun row => row.check prior) = true) (corner : Fin 40320) :
    RowSound (radius + 1) corner (packColumnBits (savedColumnLayer rows corner)) := by
  unfold savedColumnLayer
  cases found : rows.find? (fun r => r.corner == corner) with
  | none =>
    have empty : packColumnBits 0 = 0 := by decide +kernel
    simp only [Option.map_none, Option.getD_none, empty]
    exact RowSound.zero _ _
  | some row =>
    have used := List.mem_of_find?_eq_some found
    have key := beq_iff_eq.mp (List.find?_some (p := fun r : SavedColumnRow => r.corner == corner) found)
    have sound := SavedColumnRow.sound proved (List.all_eq_true.mp checked row used)
    rw [key] at sound
    simpa only [Option.map_some, Option.getD_some] using sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
