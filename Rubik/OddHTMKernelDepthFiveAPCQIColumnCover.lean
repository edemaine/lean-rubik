module

public import Rubik.OddHTMKernelCosetLaneCoverage
public import Rubik.OddHTMKernelCosetFusedRoutes
public import Rubik.OddHTMKernelDepthFiveAPCQIColumnShifts
public import Rubik.OddHTMKernelDepthFiveAPCQIMiddleRoutes
public import Rubik.OddHTMKernelDepthFiveSeedRows
import Mathlib.Tactic

/-! The five APCQI cosets share the same subgroup replay and row checks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192

def depthFiveAPCQIRadius (j : Fin 13) : Nat := 20 - depthFiveAPCQIEntryBound j

private theorem depthFiveAPCQIEntry_budget (i : Fin 5) (j : Fin 13) :
    (depthFiveAPCQIEntry i j).moves.length + depthFiveAPCQIRadius j ≤ 20 := by
  have fit := depthFiveAPCQIEntry_fits i j
  have limit : depthFiveAPCQIEntryBound j ≤ 20 := by fin_cases j <;> decide +kernel
  unfold depthFiveAPCQIRadius
  omega

abbrev APCQIColumns := Fin 13 → Fin 40320 → Nat
abbrev APCQILanes := Fin 13 → Fin 40320 → RawLanes

def apcqiColumnUnion (prior : APCQIColumns) : List (CosetColumnSource 13) → Nat
  | [] => 0
  | s :: rest => s.pullFused apcqiColumnShift (prior s.entry) ||| apcqiColumnUnion prior rest

private theorem apcqiColumnUnion_sound (i : Fin 5) {prior : APCQIColumns} {corner : Fin 40320}
    {sources : List (CosetColumnSource 13)}
    (rows : ∀ j c, RawColumnSound (depthFiveAPCQIRadius j) c (prior j c))
    (checked : sources.all (fun s => s.check (depthFiveAPCQIEntry 0) corner) = true) :
    RawCosetColumnSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 corner
      (apcqiColumnUnion prior sources) := by
  induction sources with
  | nil =>
    intro g _ absent
    simp [apcqiColumnUnion] at absent
  | cons s rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    have first : s.check (depthFiveAPCQIEntry i) corner = true := head
    rw [apcqiColumnUnion, s.pullFused_eq]
    exact (CosetColumnSource.sound (depthFiveAPCQIEntry_checked i s.entry)
      (depthFiveAPCQIEntry_budget i s.entry) (apcqiColumnShift_valid s.entry) (rows s.entry) first).or (ih tail)

def apcqiLaneUnion (lanes : APCQILanes) (lane : Fin 24) : List (CosetColumnSource 13) → Nat
  | [] => 0
  | s :: rest =>
    s.pullLaneFused apcqiMiddlePull apcqiColumnShift lanes lane ||| apcqiLaneUnion lanes lane rest

private theorem apcqiLaneUnion_eq (i : Fin 5) (lanes : APCQILanes) (lane : Fin 24)
    (sources : List (CosetColumnSource 13)) :
    apcqiLaneUnion lanes lane sources =
      cosetLaneUnion (depthFiveAPCQIEntry i) apcqiColumnShift lanes lane sources := by
  induction sources with
  | nil => rfl
  | cons s rest ih =>
    simp only [apcqiLaneUnion, cosetLaneUnion, s.pullLaneFused_eq (apcqiMiddlePull_valid i), ih]

structure APCQIRowSources where
  columns : List (CosetColumnSource 13)
  lanes : List (CosetColumnSource 13)

def APCQIRowSources.check (row : APCQIRowSources) (prior : APCQIColumns) (lanes : APCQILanes)
    (corner : Fin 40320) : Bool :=
  row.columns.all (fun s => s.check (depthFiveAPCQIEntry 0) corner) &&
    (row.columns.any (fun s => prior s.entry s.anchor == rawFullColumns) ||
      (row.lanes.all (fun s => s.check (depthFiveAPCQIEntry 0) corner) &&
        checkCosetLaneCoverage corner (apcqiColumnUnion prior row.columns)
          (fun lane => apcqiLaneUnion lanes lane row.lanes)
          (cosetRepairLane depthFiveAPCQIHolePositions corner)))

theorem APCQIRowSources.sound (i : Fin 5) {row : APCQIRowSources} {prior : APCQIColumns}
    {lanes : APCQILanes} {corner : Fin 40320}
    (columnsSound : ∀ j c, RawColumnSound (depthFiveAPCQIRadius j) c (prior j c))
    (lanesSound : ∀ j c, RawLaneSound (depthFiveAPCQIRadius j) c (lanes j c))
    (checked : row.check prior lanes corner = true) :
    CosetRowSound (eval action ((depthFiveAPCQIBase i).map turnAt)) 20 corner physicalBits := by
  obtain ⟨whole, checked⟩ := Bool.and_eq_true_iff.mp checked
  rcases Bool.or_eq_true_iff.mp checked with full | covered
  · obtain ⟨source, used, entire⟩ := List.any_eq_true.mp full
    have sourceCheck : source.check (depthFiveAPCQIEntry i) corner = true :=
      List.all_eq_true.mp whole source used
    have sound := CosetColumnSource.sound (depthFiveAPCQIEntry_checked i source.entry)
      (depthFiveAPCQIEntry_budget i source.entry) (apcqiColumnShift_valid source.entry)
      (columnsSound source.entry) sourceCheck
    intro g hc _
    apply sound g hc
    unfold CosetColumnSource.pull
    rw [RawColumnRoute.apply_testBit (apcqiColumnShift_valid source.entry),
      RawColumnRoute.apply_testBit (phaseRawOrbitRoute_valid source.axis source.invert),
      beq_iff_eq.mp entire, rawFullColumns, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _)
  · obtain ⟨partialRows, covered⟩ := Bool.and_eq_true_iff.mp covered
    have partialCheck : row.lanes.all (fun s => s.check (depthFiveAPCQIEntry i) corner) = true := partialRows
    apply checkCosetLaneCoverage_sound (apcqiColumnUnion_sound i columnsSound whole)
    · have sound := cosetLaneUnion_sound (fun j => CosetEntryWord.hit (depthFiveAPCQIEntry_checked i j))
        (depthFiveAPCQIEntry_budget i) apcqiColumnShift_valid lanesSound partialCheck
      simpa only [← apcqiLaneUnion_eq i] using sound
    · exact cosetRepairLane_sound (depthFiveAPCQIRepairs_sound i corner)
    · exact covered

theorem depthFiveAPCQI_solved_of_shared_columns (i : Fin 5) {prior : APCQIColumns} {lanes : APCQILanes}
    (columnsSound : ∀ j c, RawColumnSound (depthFiveAPCQIRadius j) c (prior j c))
    (lanesSound : ∀ j c, RawLaneSound (depthFiveAPCQIRadius j) c (lanes j c))
    (rows : ∀ c ∉ depthFiveAPCQISeedCorners, ∃ row : APCQIRowSources, row.check prior lanes c = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action ((depthFiveAPCQIBase i).map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFiveAPCQIBase i) _ reachable phase
  intro c
  by_cases seeded : c ∈ depthFiveAPCQISeedCorners
  · exact depthFiveAPCQISeedRows_sound i seeded
  · obtain ⟨row, checked⟩ := rows c seeded
    exact row.sound i columnsSound lanesSound checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
