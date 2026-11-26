module

public import Rubik.OddHTMKernelDepthFiveAPCQIColumnCover
public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Check saved corner images once and replay each outer-edge swap directly. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def apcqiRecordedCorners (j : Fin 13) : Vector (Fin 8) 8 :=
  (#v[#v[0, 1, 2, 3, 4, 5, 6, 7],
    #v[0, 1, 2, 3, 7, 6, 5, 4],
    #v[1, 5, 4, 3, 6, 2, 0, 7],
    #v[2, 5, 4, 0, 6, 1, 3, 7],
    #v[0, 5, 2, 6, 4, 1, 3, 7],
    #v[0, 6, 2, 5, 7, 1, 3, 4],
    #v[1, 3, 4, 5, 6, 2, 7, 0],
    #v[1, 2, 4, 0, 6, 5, 3, 7],
    #v[2, 0, 4, 5, 6, 1, 7, 3],
    #v[2, 1, 4, 3, 6, 5, 0, 7],
    #v[0, 5, 2, 6, 4, 1, 3, 7],
    #v[0, 6, 2, 5, 7, 1, 3, 4],
    #v[4, 6, 7, 0, 3, 1, 5, 2]] : Vector (Vector (Fin 8) 8) 13)[j.val]

theorem apcqiRecordedCorners_correct (j : Fin 13) (k : Fin 8) :
    (apcqiRecordedCorners j)[k.val] = corners (routedPhaseWord (depthFiveAPCQIEntry 0 j).shift) k := by
  suffices checked : (List.finRange 8).all (fun a =>
      (apcqiRecordedCorners j)[a.val] == corners (routedPhaseWord (depthFiveAPCQIEntry 0 j).shift) a) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked k (List.mem_finRange k))
  fin_cases j <;> decide +kernel

def apcqiFastColumnUnion (prior : APCQIColumns) : List (CosetColumnSource 13) → Nat
  | [] => 0
  | source :: rest =>
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (apcqiColumnShift source.entry).applyFast (orbit.applyFast (prior source.entry source.anchor)) |||
      apcqiFastColumnUnion prior rest

private theorem apcqiFastColumnUnion_eq (prior : APCQIColumns) (sources : List (CosetColumnSource 13)) :
    apcqiFastColumnUnion prior sources = apcqiColumnUnion prior sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [apcqiFastColumnUnion, apcqiColumnUnion, CosetColumnSource.pullFused, ih,
      RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
      RawColumnRoute.applyFast_eq (apcqiColumnShift_valid _)]

def apcqiFastLaneUnion (lanes : APCQILanes) (lane : Fin 24) : List (CosetColumnSource 13) → Nat
  | [] => 0
  | source :: rest =>
    let rank := orbitMiddlePull source.axis source.invert (apcqiMiddlePull source.entry lane)
    let bits := (lanes source.entry source.anchor).get rank
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (apcqiColumnShift source.entry).applyFast (orbit.applyFast bits) ||| apcqiFastLaneUnion lanes lane rest

private theorem apcqiFastLaneUnion_eq (lanes : APCQILanes) (lane : Fin 24) (sources : List (CosetColumnSource 13)) :
    apcqiFastLaneUnion lanes lane sources = apcqiLaneUnion lanes lane sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [apcqiFastLaneUnion, apcqiLaneUnion, CosetColumnSource.pullLaneFused, ih,
      RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
      RawColumnRoute.applyFast_eq (apcqiColumnShift_valid _)]

def APCQIRowSources.checkFast (row : APCQIRowSources) (prior : APCQIColumns) (lanes : APCQILanes)
    (corner : Fin 40320) : Bool :=
  row.columns.all (fun s => s.checkRecorded apcqiRecordedCorners corner) &&
    (row.columns.any (fun s => prior s.entry s.anchor == rawFullColumns) ||
      (row.lanes.all (fun s => s.checkRecorded apcqiRecordedCorners corner) &&
        checkCosetLaneCoverage corner (apcqiFastColumnUnion prior row.columns)
          (fun lane => apcqiFastLaneUnion lanes lane row.lanes)
          (cosetRepairLane depthFiveAPCQIHolePositions corner)))

theorem APCQIRowSources.check_of_fast {row : APCQIRowSources} {prior : APCQIColumns} {lanes : APCQILanes}
    {corner : Fin 40320} (checked : row.checkFast prior lanes corner = true) :
    row.check prior lanes corner = true := by
  have geometry {sources : List (CosetColumnSource 13)}
      (checkedSources : sources.all (fun s => s.checkRecorded apcqiRecordedCorners corner) = true) :
      sources.all (fun s => s.check (depthFiveAPCQIEntry 0) corner) = true :=
    List.all_eq_true.mpr fun s used =>
      s.check_of_recorded apcqiRecordedCorners_correct (List.all_eq_true.mp checkedSources s used)
  obtain ⟨columns, checked⟩ := Bool.and_eq_true_iff.mp checked
  apply Bool.and_eq_true_iff.mpr
  refine ⟨geometry columns, ?_⟩
  rcases Bool.or_eq_true_iff.mp checked with full | rest
  · exact Bool.or_eq_true_iff.mpr (Or.inl full)
  · obtain ⟨sourceLanes, covered⟩ := Bool.and_eq_true_iff.mp rest
    simp only [apcqiFastColumnUnion_eq, apcqiFastLaneUnion_eq] at covered
    exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨geometry sourceLanes, covered⟩))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
