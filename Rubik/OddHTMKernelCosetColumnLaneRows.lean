module

public import Rubik.OddHTMKernelCosetColumnRadii
public import Rubik.OddHTMKernelFastRepairLanes

/-! A coset row can use complete columns, partial lanes, and explicit exceptions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

structure CosetColumnLaneSources (n : Nat) where
  columns : List (CosetColumnSource n)
  lanes : List (CosetColumnSource n)
  missing : Nat

private theorem cover_remaining_eq (wanted first second : Nat) :
    let remaining := wanted ^^^ (wanted &&& first)
    ((remaining &&& second) == remaining) = ((wanted &&& (first ||| second)) == wanted) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro checked <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h := congrArg (fun n : Nat => n.testBit i) checked <;>
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or] at h ⊢ <;>
    cases hw : wanted.testBit i <;> cases hf : first.testBit i <;>
    cases hs : second.testBit i <;> simp_all

def checkRemainingLane (wanted lane repairs exceptions : Nat) : Bool :=
  let remaining := wanted ^^^ (wanted &&& lane)
  if remaining = 0 then true else
    let unrepaired := remaining ^^^ (remaining &&& repairs)
    if unrepaired = 0 then true else (unrepaired &&& exceptions) == unrepaired

theorem checkRemainingLane_eq (wanted lane repairs exceptions : Nat) :
    checkRemainingLane wanted lane repairs exceptions =
      ((wanted &&& (lane ||| (repairs ||| exceptions))) == wanted) := by
  unfold checkRemainingLane
  dsimp only
  rw [← cover_remaining_eq wanted lane (repairs ||| exceptions)]
  split
  · rename_i done
    simp only [done, Nat.zero_and, beq_self_eq_true]
  · rw [← cover_remaining_eq _ repairs exceptions]
    split
    · rename_i done
      simp only [done, Nat.zero_and, beq_self_eq_true]
    · rfl

def checkCosetMissingLanes (corner : Fin 40320) (missing : Nat)
    (lanes repairs exceptions : Fin 24 → Nat) : Bool :=
  (missing == 0) || (List.finRange 24).all fun m =>
    let required := missing &&& allowedRawEdgeRanks corner m
    if required = 0 then true else checkRemainingLane required (lanes m) (repairs m) (exceptions m)

theorem checkCosetMissingLanes_eq (corner : Fin 40320) (columns missing : Nat)
    (lanes repairs exceptions : Fin 24 → Nat) :
    rawFullColumns ^^^ columns = missing →
      checkCosetMissingLanes corner missing lanes repairs exceptions =
        checkCosetLaneCoverage corner columns lanes (fun m => repairs m ||| exceptions m) := by
  rintro rfl
  simp only [checkCosetMissingLanes, checkCosetLaneCoverage, checkRemainingLane_eq]

def cosetLaneFusedUnion {n : Nat} (middlePull : Fin n → Fin 24 → Fin 24)
    (routes : Fin n → RawColumnRoute) (prior : Fin n → Fin 40320 → RawLanes) (m : Fin 24) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest =>
    source.pullLaneFused middlePull routes prior m ||| cosetLaneFusedUnion middlePull routes prior m rest

private theorem cosetLaneFusedUnion_eq {n : Nat} {entries : Fin n → CosetEntryWord}
    {middlePull : Fin n → Fin 24 → Fin 24}
    (middleValid : ∀ j m, middlePull j m = (step (routedPhaseWord (entries j).shift) (0, 0, m)).2.2)
    (routes : Fin n → RawColumnRoute) (prior : Fin n → Fin 40320 → RawLanes) (m : Fin 24)
    (sources : List (CosetColumnSource n)) :
    cosetLaneFusedUnion middlePull routes prior m sources = cosetLaneUnion entries routes prior m sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [cosetLaneFusedUnion, cosetLaneUnion, source.pullLaneFused_eq middleValid, ih]

def CosetColumnLaneSources.check {n : Nat} (row : CosetColumnLaneSources n)
    (images : Fin n → Vector (Fin 8) 8) (middlePull : Fin n → Fin 24 → Fin 24)
    (routes : Fin n → RawColumnRoute) (columns : CosetColumnRows n)
    (lanes : Fin n → Fin 40320 → RawLanes) (corner : Fin 40320)
    (repairs : Fin 24 → Nat) (exceptions : List DensePhaseTwo) : Bool :=
  row.columns.all (fun source => source.checkRecorded images corner) &&
    (row.columns.any (fun source => columns source.entry source.anchor == rawFullColumns) ||
      (row.lanes.all (fun source => source.checkRecorded images corner) &&
        (((rawFullColumns ^^^ cosetColumnUnionAt routes columns row.columns) == row.missing) &&
          checkCosetMissingLanes corner row.missing
            (fun m => cosetLaneFusedUnion middlePull routes lanes m row.lanes)
            repairs (cosetRepairLaneFast exceptions corner))))

theorem CosetColumnLaneSources.sound {n budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat}
    {images : Fin n → Vector (Fin 8) 8} {middlePull : Fin n → Fin 24 → Fin 24}
    {routes : Fin n → RawColumnRoute} {columns : CosetColumnRows n}
    {lanes : Fin n → Fin 40320 → RawLanes} {corner : Fin 40320} {row : CosetColumnLaneSources n}
    {repairs : Fin 24 → Nat} {exceptions : List DensePhaseTwo}
    (entriesChecked : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (imagesCorrect : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] = corners (routedPhaseWord (entries j).shift) k)
    (middleValid : ∀ j m, middlePull j m = (step (routedPhaseWord (entries j).shift) (0, 0, m)).2.2)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (columnsSound : ∀ j c, RawColumnSound (radius j) c (columns j c))
    (lanesSound : ∀ j c, RawLaneSound (radius j) c (lanes j c))
    (repairsSound : RawCosetLaneSound (eval action (base.map turnAt)) budget corner repairs)
    (checked : row.check images middlePull routes columns lanes corner repairs exceptions = true) :
    CosetRowSound (eval action (base.map turnAt)) budget corner
      (physicalBits ^^^ rowBits corner (exceptions.map pairedOfLegacy)) := by
  obtain ⟨columnGeometry, rest⟩ := Bool.and_eq_true_iff.mp checked
  have checkSources {sources : List (CosetColumnSource n)}
      (h : sources.all (fun source => source.checkRecorded images corner) = true) :
      sources.all (fun source => source.check entries corner) = true :=
    List.all_eq_true.mpr fun source used => source.check_of_recorded imagesCorrect
      (List.all_eq_true.mp h source used)
  rcases Bool.or_eq_true_iff.mp rest with full | covered
  · obtain ⟨source, used, entire⟩ := List.any_eq_true.mp full
    intro g hc _
    exact CosetColumnSource.sound_full (entriesChecked source.entry) (fit source.entry) (valid source.entry)
      (columnsSound source.entry) (List.all_eq_true.mp (checkSources columnGeometry) source used)
      (beq_iff_eq.mp entire) g hc
  · obtain ⟨laneGeometry, rest⟩ := Bool.and_eq_true_iff.mp covered
    obtain ⟨missing, cover⟩ := Bool.and_eq_true_iff.mp rest
    apply checkCosetLaneCoverage_sound_except
      (cosetColumnUnionAt_sound entriesChecked fit valid columnsSound (checkSources columnGeometry))
    · have solved := cosetLaneUnion_sound (fun j => CosetEntryWord.hit (entriesChecked j)) fit valid
        lanesSound (checkSources laneGeometry)
      simpa only [← cosetLaneFusedUnion_eq middleValid] using solved
    · exact repairsSound
    · simpa only [checkCosetMissingLanes_eq _ _ _ _ _ _ (beq_iff_eq.mp missing), cosetRepairLaneFast_eq] using cover

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
