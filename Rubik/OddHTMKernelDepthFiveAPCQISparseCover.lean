module

public import Rubik.OddHTMKernelDepthFiveAPCQICoverSupport
public import Rubik.OddHTMRoutedPhaseMiddleCacheReplay
import Mathlib.Tactic

/-! Check saved source ranks for the few edge columns that need lane certificates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo Network WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem rawColumnHoleMask_testBit_false (missing : List (Fin 40320))
    {i : Nat} (outside : 40320 ≤ i) : (rawColumnHoleMask missing).testBit i = false := by
  induction missing with
  | nil => simp [rawColumnHoleMask]
  | cons e rest ih =>
    have ne : e.val ≠ i := (e.isLt.trans_le outside).ne
    simp [rawColumnHoleMask, Nat.testBit_or, ih, ne]

theorem checkCosetLaneCoverage_of_missing {corner : Fin 40320} {columns : Nat}
    {missing : List (Fin 40320)} {lanes repairs : Fin 24 → Nat}
    (needed : rawFullColumns ^^^ columns = rawColumnHoleMask missing)
    (hits : ∀ e ∈ missing, ∀ m, (allowedRawEdgeRanks corner m).testBit e.val = true →
      (lanes m ||| repairs m).testBit e.val = true) :
    checkCosetLaneCoverage corner columns lanes repairs = true := by
  unfold checkCosetLaneCoverage
  rw [needed]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro m _
  dsimp only
  split
  · rfl
  · apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    if pos : i < 40320 then
      let e : Fin 40320 := ⟨i, pos⟩
      cases mask : (rawColumnHoleMask missing).testBit i
      · rfl
      · cases allowed : (allowedRawEdgeRanks corner m).testBit i
        · rfl
        · exact hits e ((rawColumnHoleMask_marked missing e).mp mask) m allowed
    else
      rw [rawColumnHoleMask_testBit_false missing (Nat.le_of_not_gt pos)]
      rfl

private theorem recordedMiddleOrbit_eq (a : Fin 16) (inv : Bool) (m : Fin 24) :
    savedMiddleOrbit a inv m = orbitMiddlePull a inv m := by
  suffices checked : (List.finRange 24).all (fun i =>
      savedMiddleOrbit a inv i == orbitMiddlePull a inv i) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked m (List.mem_finRange m))
  fin_cases a <;> cases inv <;> decide +kernel

def apcqiProbeRank (source : CosetColumnSource 13) (edge : Fin 40320) : Nat :=
  let shifted := routeIndex (apcqiColumnShift source.entry).stages edge.val
  routeIndex (phaseFusedOrbitRoute source.axis source.invert).stages shifted

def apcqiProbeBit (source : CosetColumnSource 13) (rank : Fin 40320) (lanes : APCQILanes)
    (lane : Fin 24) : Bool :=
  let mid := savedMiddleOrbit source.axis source.invert (apcqiMiddlePull source.entry lane)
  ((lanes source.entry source.anchor).get mid).testBit rank.val

private theorem apcqiProbeBit_eq (source : CosetColumnSource 13) (edge rank : Fin 40320)
    (lanes : APCQILanes) (lane : Fin 24) (mapped : apcqiProbeRank source edge = rank.val) :
    apcqiProbeBit source rank lanes lane =
      (source.pullLaneFused apcqiMiddlePull apcqiColumnShift lanes lane).testBit edge.val := by
  simp only [apcqiProbeBit, CosetColumnSource.pullLaneFused, recordedMiddleOrbit_eq,
    RawColumnRoute.apply_testBit (apcqiColumnShift_valid _),
    RawColumnRoute.apply_testBit (phaseFusedOrbitRoute_valid _ _)]
  rw [← mapped]
  simp only [apcqiProbeRank, (apcqiColumnShift_valid _).pull, (phaseFusedOrbitRoute_valid _ _).pull]

private theorem apcqiLaneUnion_testBit (lanes : APCQILanes) (lane : Fin 24) (edge : Fin 40320)
    (sources : List (CosetColumnSource 13)) :
    (apcqiFastLaneUnion lanes lane sources).testBit edge.val =
      sources.any (fun s => (s.pullLaneFused apcqiMiddlePull apcqiColumnShift lanes lane).testBit edge.val) := by
  induction sources with
  | nil => simp [apcqiFastLaneUnion]
  | cons s rest ih =>
    simp only [apcqiFastLaneUnion, CosetColumnSource.pullLaneFused, Nat.testBit_or, List.any_cons, ih,
      RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
      RawColumnRoute.applyFast_eq (apcqiColumnShift_valid _)]

abbrev APCQIGap := Fin 40320 × List (Fin 40320)

def APCQIRowSources.checkSparse (row : APCQIRowSources) (prior : APCQIColumns) (lanes : APCQILanes)
    (corner : Fin 40320) (missing : List APCQIGap) : Bool :=
  row.columns.all (fun s => s.checkRecorded apcqiRecordedCorners corner) &&
    (row.columns.any (fun s => prior s.entry s.anchor == rawFullColumns) ||
      (row.lanes.all (fun s => s.checkRecorded apcqiRecordedCorners corner) &&
        ((rawFullColumns ^^^ apcqiFastColumnUnion prior row.columns) ==
          rawColumnHoleMask (missing.map Prod.fst)) &&
        missing.all fun (target, sourceRanks) =>
          let probes := row.lanes.zip sourceRanks
          probes.all (fun (source, rank) => apcqiProbeRank source target == rank.val) &&
          (List.finRange 24).all fun m =>
            !(allowedRawEdgeRanks corner m).testBit target.val ||
            (probes.any (fun (source, rank) => apcqiProbeBit source rank lanes m) ||
              (cosetRepairLane depthFiveAPCQIHolePositions corner m).testBit target.val)))

theorem APCQIRowSources.checkFast_of_sparse {row : APCQIRowSources} {prior : APCQIColumns} {lanes : APCQILanes}
    {corner : Fin 40320} {missing : List APCQIGap} (checked : row.checkSparse prior lanes corner missing = true) :
    row.checkFast prior lanes corner = true := by
  obtain ⟨columns, checked⟩ := Bool.and_eq_true_iff.mp checked
  apply Bool.and_eq_true_iff.mpr
  refine ⟨columns, Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp checked with full | rest
  · exact Or.inl full
  · obtain ⟨geometryAndMask, covered⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨sourceLanes, needed⟩ := Bool.and_eq_true_iff.mp geometryAndMask
    refine Or.inr (Bool.and_eq_true_iff.mpr
      ⟨sourceLanes, checkCosetLaneCoverage_of_missing (beq_iff_eq.mp needed) ?_⟩)
    intro e he m allowed
    obtain ⟨⟨target, ranks⟩, used, rfl⟩ := List.mem_map.mp he
    obtain ⟨valid, hits⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered (target, ranks) used)
    have hit := List.all_eq_true.mp hits m (List.mem_finRange m)
    simp only [allowed, Bool.not_true, Bool.false_or] at hit
    rw [Nat.testBit_or]
    apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp hit with probe | repair
    · obtain ⟨⟨source, rank⟩, member, matched⟩ := List.any_eq_true.mp probe
      have mapped := beq_iff_eq.mp (List.all_eq_true.mp valid (source, rank) member)
      rw [apcqiLaneUnion_testBit]
      exact Or.inl (List.any_eq_true.mpr ⟨source, (List.of_mem_zip member).1,
        (apcqiProbeBit_eq source target rank lanes m mapped).symm ▸ matched⟩)
    · exact Or.inr repair

abbrev APCQIGapBlock := Vector (List APCQIGap) 64

def checkAPCQISparseCoverBlock (b : Fin 630) (block : APCQICoverBlock) (gaps : APCQIGapBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := apcqiBlockCorner b i
    apcqiSavedSeeds.testBit c.val || block[i.val].checkSparse
      (fun j k => (apcqiSubgroupRows j k).1) (fun j k => (apcqiSubgroupRows j k).2) c gaps[i.val]

theorem checkAPCQICoverBlock_of_sparse {b : Fin 630} {block : APCQICoverBlock} {gaps : APCQIGapBlock}
    (checked : checkAPCQISparseCoverBlock b block gaps = true) : checkAPCQICoverBlock b block = true := by
  apply List.all_eq_true.mpr
  intro i mem
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checked i mem) with seeded | replay
  · exact Or.inl seeded
  · exact Or.inr (APCQIRowSources.checkFast_of_sparse replay)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
