module

public import Rubik.OddHTMPackedCoset
public import Rubik.OddHTMShallowPatch
public import Rubik.OddHTMShiftTable
public import Rubik.OddHTMTranslationMemo
import Mathlib.Tactic

/-! Word certificates for the packed two-layer coset checker. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

/-- Form two consecutive layers with a single expansion up to the smaller radius. -/
def consecutivePhaseTwoLayers (radius : Nat) : ByteArray × ByteArray :=
  let pulls := fastPhaseTwoRowPulls
  let lower := parallelRowPasses pulls (rowSingleton (rowCoords (1 : preservedPhase))) radius
  (gatherRowsParallel pulls lower, lower)

theorem consecutivePhaseTwoLayers_eq (radius : Nat) :
    consecutivePhaseTwoLayers radius = (phaseTwoLayer (radius + 1), phaseTwoLayer radius) := by
  simp only [consecutivePhaseTwoLayers, fastPhaseTwoRowPulls_eq, phaseTwoLayer, parallelRowPasses,
    Nat.fold_succ]

theorem entryShift_hit {base other : List Turn} {shift : preservedPhase} {depth : Nat}
    (h : entryShift base other = some shift) (hlen : other.length ≤ depth) :
    CosetHit (eval action base) depth shift.val := by
  refine cosetHit_iff.mpr ⟨shift.property.2, undo inverseTurn other, ?_, ?_⟩
  · rwa [undo_length]
  · rw [eval_undo action inverseTurn inverseTurn_action, entryShift_value h]

theorem baseEntry_hit (word : List Turn) {depth : Nat} (h : word.length ≤ depth) :
    CosetHit (eval action word) depth (1 : preservedPhase).val := by
  refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, undo inverseTurn word, ?_, ?_⟩
  · rwa [undo_length]
  · rw [eval_undo action inverseTurn inverseTurn_action, inv_mul_cancel]
    rfl

def entryShiftsThrough (base : List Turn) (depth : Nat) (words : List (List Turn)) :
    List preservedPhase :=
  words.filterMap fun w => if w.length ≤ depth then entryShift base w else none

theorem entryShiftsThrough_sound (base : List Turn) (depth : Nat) (words : List (List Turn)) :
    ∀ a ∈ entryShiftsThrough base depth words, CosetHit (eval action base) depth a.val := by
  intro a ha
  obtain ⟨w, _, h⟩ := List.mem_filterMap.mp ha
  split at h
  · exact entryShift_hit h (by assumption)
  · contradiction

def decodePackedWord (word : String) : Option (List Turn) :=
  word.toList.mapM fun c =>
    if 'A' ≤ c ∧ c ≤ 'R' then turns[c.toNat - 'A'.toNat]? else none

def decodePackedWords (line : String) : Option (List (List Turn)) :=
  ((line.splitOn " ").filter fun w => !w.isEmpty).mapM decodePackedWord

structure PackedEntryJob where
  base : List Turn
  primary : List Turn
  early : List (List Turn)
  late : List (List Turn)

def PackedEntryJob.check (job : PackedEntryJob) (depth lateDepth : Nat)
    (layer lower : ByteArray) (pull : preservedPhase → RowPull)
    (residual : preservedPhase → Array MissingRow) : Bool :=
  job.base.length ≤ depth && job.primary.length ≤ depth &&
    match entryShift job.base job.primary with
    | none => false
    | some a =>
      checkPackedRemaining layer lower (residual a) pull
        (entryShiftsThrough job.base depth job.early)
        (entryShiftsThrough job.base lateDepth job.late)

theorem PackedEntryJob.check_sound {job : PackedEntryJob} {layer lower : ByteArray}
    {depth radius lateDepth lateRadius : Nat}
    {pull : preservedPhase → RowPull} {residual : preservedPhase → Array MissingRow}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hresidual : ∀ a, residual a = packedShiftResidual layer (missingRows layer) a)
    (hball : RowSound 1 radius layer) (hlower : RowSound 1 lateRadius lower)
    (hbudget : lateDepth + lateRadius ≤ depth + radius)
    (hcheck : job.check depth lateDepth layer lower pull residual = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy (depth + radius) g := by
  simp only [PackedEntryJob.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hbase, hprimary⟩, hcheck⟩ := hcheck
  cases ha : entryShift job.base job.primary with
  | none => simp [ha] at hcheck
  | some a =>
    simp only [ha] at hcheck
    rw [hresidual] at hcheck
    apply solvedBy_of_coset_coverage (wordPosition job.base) _ hg hphase
    exact checkPackedRemaining_sound hpull (baseEntry_hit _ hbase) (entryShift_hit ha hprimary)
      (entryShiftsThrough_sound _ _ _) (entryShiftsThrough_sound _ _ _) hball hlower hbudget hcheck

def PackedEntryJob.shifts (job : PackedEntryJob) (depth lateDepth : Nat) : List preservedPhase :=
  (entryShift job.base job.primary).toList ++
    entryShiftsThrough job.base depth job.early ++ entryShiftsThrough job.base lateDepth job.late

/-- Check a list of word certificates using shared pull tables and residual rows. -/
def packedEntryJobsCheck (jobs : List PackedEntryJob) (depth lateDepth : Nat)
    (layer lower : ByteArray) : Bool :=
  let shifts := jobs.flatMap fun job => job.shifts depth lateDepth
  let pulls := TranslationMemo.build shifts (fun a => fastRowPull a⁻¹)
  let holes := missingRows layer
  let primary := jobs.filterMap fun job => entryShift job.base job.primary
  let residuals := TranslationMemo.build primary (fun a => subtractRows layer (pulls.get a) holes)
  jobs.all fun job => job.check depth lateDepth layer lower pulls.get residuals.get

theorem packedEntryJobsCheck_sound {jobs : List PackedEntryJob} {layer lower : ByteArray}
    {depth radius lateDepth lateRadius : Nat}
    (hball : RowSound 1 radius layer) (hlower : RowSound 1 lateRadius lower)
    (hbudget : lateDepth + lateRadius ≤ depth + radius)
    (hcheck : packedEntryJobsCheck jobs depth lateDepth layer lower = true)
    {job : PackedEntryJob} (hj : job ∈ jobs) {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy (depth + radius) g := by
  unfold packedEntryJobsCheck at hcheck
  apply PackedEntryJob.check_sound _ _ hball hlower hbudget (List.all_eq_true.mp hcheck job hj) hg hphase
  · intro a
    rw [TranslationMemo.build_get, fastRowPull_eq]
  · intro a
    rw [TranslationMemo.build_get, TranslationMemo.build_get, packedShiftResidual]

end Rubik.Cube.Odd.HTM
