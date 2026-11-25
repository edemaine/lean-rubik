module

public import Rubik.OddHTMRoutedPhaseLanes
import Mathlib.Tactic

/-! Store the lanes independently so a checker can retrieve a predecessor lane
without decoding the other 23 lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network

abbrev SavedLanes := Vector Nat 24

def savedLane (row : SavedLanes) (m : Fin 24) : Nat :=
  row[m.val] % 2 ^ 20160

def packSavedLanes (row : SavedLanes) : Nat :=
  packRows 20160 ((List.finRange 24).map fun m => row[m.val])

theorem laneAt_packSavedLanes (row : SavedLanes) (m : Fin 24) :
    laneAt (packSavedLanes row) m = savedLane row m := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [laneAt, savedLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : j < 20160
  · simp only [decide_eq_true h, Bool.true_and]
    have hm : m.val < ((List.finRange 24).map fun k => row[k.val]).length := by simp
    rw [packSavedLanes, packRows_testBit _ _ _ _ h, List.getElem?_eq_getElem hm,
      Option.getD_some, List.getElem_map, List.getElem_finRange]
    rfl
  · simp [h]

def gatherSavedLane (m : Fin 24) (prior : SavedLanes)
    (sources : List (RowPull × SavedLanes)) : Nat :=
  sources.foldl (fun bits (pull, row) =>
    let lane := savedLane row (pull.middle m)
    bits ||| if lane = 0 then 0 else applyLaneRoute pull.edge lane % 2 ^ 20160)
    (savedLane prior m)

theorem gatherSavedLane_eq (m : Fin 24) (prior : SavedLanes)
    (sources : List (RowPull × SavedLanes)) :
    gatherSavedLane m prior sources =
      gatherLane m (packSavedLanes prior) (sources.map fun (p, row) => (p, packSavedLanes row)) := by
  simp only [gatherSavedLane, gatherLane, List.foldl_map, RowPull.moveLane, laneAt_packSavedLanes]

structure SavedLaneRow where
  corner : Fin 40320
  lanes : SavedLanes
  predecessors : List (Fin 10 × Fin 40320)

def SavedLaneRow.asIndexed (r : SavedLaneRow) : IndexedRow :=
  ⟨r.corner, packSavedLanes r.lanes, r.predecessors⟩

def SavedLaneRow.check (r : SavedLaneRow) (prior : Fin 40320 → SavedLanes) : Bool :=
  r.asIndexed.checkPredecessors &&
    (List.finRange 24).all fun m =>
      let want := savedLane r.lanes m
      if want = 0 then true else
        let sources := r.predecessors.map fun (t, c) => (recordedMoves[t.val].pull, prior c)
        (want &&& gatherSavedLane m (prior r.corner) sources) == want

theorem SavedLaneRow.check_eq (r : SavedLaneRow) (prior : Fin 40320 → SavedLanes) :
    r.check prior = r.asIndexed.check (fun c => packSavedLanes (prior c)) := by
  simp only [SavedLaneRow.check, IndexedRow.check, checkRowLanes, SavedLaneRow.asIndexed,
    IndexedRow.sources, laneAt_packSavedLanes, gatherSavedLane_eq, List.map_map]
  rfl

def savedLaneLayer (rows : List SavedLaneRow) (c : Fin 40320) : SavedLanes :=
  match rows.find? (fun r => r.corner == c) with
  | some row => row.lanes
  | none => Vector.replicate 24 0

theorem savedLaneLayer_sound {rows : List SavedLaneRow} {radius : Nat}
    {prior : Fin 40320 → SavedLanes}
    (hp : ∀ c, RowSound radius c (packSavedLanes (prior c)))
    (checked : rows.all (fun r => r.check prior) = true) (c : Fin 40320) :
    RowSound (radius + 1) c (packSavedLanes (savedLaneLayer rows c)) := by
  unfold savedLaneLayer
  cases he : rows.find? (fun r => r.corner == c) with
  | none =>
    have hz : packSavedLanes (Vector.replicate 24 0) = 0 := by decide +kernel
    rw [hz]
    exact RowSound.zero _ _
  | some row =>
    have hm : row ∈ rows := List.mem_of_find?_eq_some he
    have found := List.find?_some (p := fun r : SavedLaneRow => r.corner == c) he
    have hc : row.corner = c := beq_iff_eq.mp found
    have h := List.all_eq_true.mp checked row hm
    rw [SavedLaneRow.check_eq] at h
    exact hc ▸ IndexedRow.sound hp h

def chooseLaneBatch (cut : Nat) (low high : Fin 40320 → SavedLanes) (c : Fin 40320) : SavedLanes :=
  if c.val < cut then low c else high c

theorem chooseLaneBatch_sound {r cut : Nat} {low high : Fin 40320 → SavedLanes}
    (hl : ∀ c, RowSound r c (packSavedLanes (low c)))
    (hh : ∀ c, RowSound r c (packSavedLanes (high c))) (c : Fin 40320) :
    RowSound r c (packSavedLanes (chooseLaneBatch cut low high c)) := by
  unfold chooseLaneBatch
  split
  · exact hl c
  · exact hh c

def initialLaneLayer (c : Fin 40320) : SavedLanes :=
  if c = 0 then Vector.ofFn (fun m => if m = 0 then 1 else 0) else Vector.replicate 24 0

theorem initialLaneLayer_sound (c : Fin 40320) :
    RowSound 0 c (packSavedLanes (initialLaneLayer c)) := by
  have he : packSavedLanes (initialLaneLayer c) = initialRow c := by
    by_cases hc : c = 0 <;>
      simp only [initialLaneLayer, initialRow, hc, ite_true, ite_false] <;> decide +kernel
  rw [he]
  exact initialRow_sound c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
