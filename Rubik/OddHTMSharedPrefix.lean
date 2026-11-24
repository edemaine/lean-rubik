module

public import Rubik.OddHTMPointWindow
public import Rubik.OddHTMCompactWindow
import Mathlib.Tactic

/-! Group certificates that use the same initial phase-two translations.
A group can compute the residual rows after its common entries once. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace SharedPrefix

def groupedEntries (base : List Turn) :
    List PackedEntryLayer → List (List (List Turn)) → List (List preservedPhase)
  | layer :: layers, words :: groups =>
    entryShiftsThrough base layer.entryDepth words :: groupedEntries base layers groups
  | _, _ => []

def checksFor (layers : List PackedEntryLayer) (shifts : List (List preservedPhase)) :
    List PackedShiftCheck :=
  (layers.zip shifts).flatMap fun (layer, entries) =>
    entries.map fun s => ⟨layer.bitmap, s, layer.entryDepth, layer.radius⟩

private theorem checksFor_groupedEntries (base : List Turn) (layers : List PackedEntryLayer)
    (groups : List (List (List Turn))) :
    checksFor layers (groupedEntries base layers groups) =
      (layers.zip groups).flatMap (fun (layer, words) =>
        (entryShiftsThrough base layer.entryDepth words).map fun s =>
          ⟨layer.bitmap, s, layer.entryDepth, layer.radius⟩) := by
  induction layers generalizing groups with
  | nil => simp [checksFor]
  | cons a as ih =>
    cases groups with
    | nil => simp [checksFor, groupedEntries]
    | cons b bs =>
      simpa [checksFor, groupedEntries] using congrArg
        (fun tail => ((entryShiftsThrough base a.entryDepth b).map fun s =>
          (⟨a.bitmap, s, a.entryDepth, a.radius⟩ : PackedShiftCheck)) ++ tail) (ih bs)

private theorem checksFor_split (layers : List PackedEntryLayer) (shifts : List (List preservedPhase))
    (n : Nat) : checksFor (layers.take n) (shifts.take n) ++
      checksFor (layers.drop n) (shifts.drop n) = checksFor layers shifts := by
  induction n generalizing layers shifts with
  | zero => simp [checksFor]
  | succ n ih =>
    cases layers with
    | nil => simp [checksFor]
    | cons a as =>
      cases shifts with
      | nil => simp [checksFor]
      | cons b bs =>
        simpa [checksFor, List.append_assoc] using congrArg
          (fun tail => (b.map fun s => (⟨a.bitmap, s, a.entryDepth, a.radius⟩ : PackedShiftCheck)) ++ tail)
          (ih as bs)

abbrev PrefixEntries := preservedPhase × List (List preservedPhase)

def prefixCode (entry : PrefixEntries) : DensePhaseTwo × List (List DensePhaseTwo) :=
  (rowCoords entry.1, entry.2.map (List.map rowCoords))

private theorem prefixCode_injective : Function.Injective prefixCode := by
  intro a b h
  have hr : Function.Injective rowCoords := densePhaseTwo.injective.comp phaseCoordinates_bijective.1
  exact Prod.ext (hr (congrArg Prod.fst h))
    (List.map_injective_iff.mpr (List.map_injective_iff.mpr hr) (congrArg Prod.snd h))

def prefixRows (layers : List PackedEntryLayer) (pull : preservedPhase → RowPull)
    (residual : preservedPhase → Array MissingRow) (entry : PrefixEntries) : Array MissingRow :=
  subtractPackedShifts (checksFor layers entry.2) (residual entry.1) pull

def withSharedPrefix (layers : List PackedEntryLayer) (pull : preservedPhase → RowPull)
    (residual : preservedPhase → Array MissingRow) (reference : Option PrefixEntries) :
    PrefixEntries → Array MissingRow :=
  match reference with
  | none => prefixRows layers pull residual
  | some known =>
    let key := prefixCode known
    let rows := prefixRows layers pull residual known
    fun p => if prefixCode p = key then rows else prefixRows layers pull residual p

private theorem withSharedPrefix_eq (layers : List PackedEntryLayer) (pull : preservedPhase → RowPull)
    (residual : preservedPhase → Array MissingRow) (reference : Option PrefixEntries)
    (entry : PrefixEntries) :
    withSharedPrefix layers pull residual reference entry = prefixRows layers pull residual entry := by
  cases reference with
  | none => rfl
  | some r =>
    simp only [withSharedPrefix]
    split
    · rename_i h
      rw [prefixCode_injective h]
    · rfl

def jobPrefix (job : PackedWindowJob) (window : PackedLayerWindow) (n : Nat) :
    Option PrefixEntries :=
  (entryShift job.base job.primary).map fun a =>
    (a, (groupedEntries job.base window.layers job.groups).take n)

/-- Use a compact pull when too few rows remain to amortize the rank table. -/
def subtractAdaptive (checks : List PackedShiftCheck) (rows : Array MissingRow)
    (pull : preservedPhase → RowPull) : Array MissingRow :=
  checks.foldl (fun prior c =>
    if prior.size ≤ 8192 then
      let compact := compactRowPull c.shift
      prior.filterMap fun r =>
        let rest := compact.subtract c.layer r
        if rest.mask == 0 then none else some rest
    else subtractRows c.layer (pull c.shift) prior) rows

private theorem subtractAdaptive_eq (checks : List PackedShiftCheck) (rows : Array MissingRow)
    (pull : preservedPhase → RowPull) (hpull : ∀ a, pull a = rowPull a⁻¹) :
    subtractAdaptive checks rows pull = subtractPackedShifts checks rows pull := by
  unfold subtractAdaptive subtractPackedShifts
  apply congrArg (fun step => List.foldl step rows checks)
  funext prior c
  split
  · simp only [subtractRows, compactRowPull_subtract_eq, hpull]
  · rfl

def checkWithPrefix (certificate : PointPatchedJob) (window : PackedLayerWindow) (n : Nat)
    (pull : preservedPhase → RowPull) (rows : PrefixEntries → Array MissingRow) : Bool :=
  let j := certificate.job
  let shifts := groupedEntries j.base window.layers j.groups
  j.groups.length == window.layers.length &&
    j.base.length ≤ window.main.entryDepth && j.primary.length ≤ window.main.entryDepth &&
    match entryShift j.base j.primary with
    | none => false
    | some a =>
      let remaining := subtractAdaptive (checksFor (window.layers.drop n) (shifts.drop n))
        (rows (a, shifts.take n)) pull
      checkPointPatch remaining
        (entryShiftsThrough j.base (window.main.entryDepth + window.main.radius) certificate.points)

private theorem checkWithPrefix_eq (j : PointPatchedJob) (window : PackedLayerWindow) (n : Nat)
    (pull : preservedPhase → RowPull) (residual : preservedPhase → Array MissingRow)
    (reference : Option PrefixEntries) (hpull : ∀ a, pull a = rowPull a⁻¹) :
    checkWithPrefix j window n pull (withSharedPrefix (window.layers.take n) pull residual reference) =
      j.check window pull residual := by
  have h := checksFor_split window.layers (groupedEntries j.job.base window.layers j.job.groups) n
  rw [checksFor_groupedEntries] at h
  have h' (a : preservedPhase) : subtractPackedShifts
      (checksFor (window.layers.drop n) ((groupedEntries j.job.base window.layers j.job.groups).drop n))
      (prefixRows (window.layers.take n) pull residual
        (a, (groupedEntries j.job.base window.layers j.job.groups).take n)) pull =
      subtractPackedShifts (j.job.probes window) (residual a) pull := by
    simp only [prefixRows]
    simp only [subtractPackedShifts] at ⊢
    rw [← List.foldl_append, h]
    rfl
  simp only [checkWithPrefix, PointPatchedJob.check, withSharedPrefix_eq, subtractAdaptive_eq _ _ _ hpull, h']
  rfl

def primaryShifts (jobs : List PointPatchedJob) : List preservedPhase :=
  jobs.filterMap fun certificate => entryShift certificate.job.base certificate.job.primary

def pullTables (jobs : List PointPatchedJob) (window : PackedLayerWindow) (n : Nat) :
    TranslationMemo RowPull :=
  let shifts := primaryShifts jobs ++ jobs.flatMap fun certificate =>
    ((groupedEntries certificate.job.base window.layers certificate.job.groups).take n).flatten
  TranslationMemo.build shifts (fun a => fastRowPull a⁻¹)

def residualTables (jobs : List PointPatchedJob) (window : PackedLayerWindow)
    (pull : preservedPhase → RowPull) : TranslationMemo (Array MissingRow) :=
  let holes := missingRows window.main.bitmap
  TranslationMemo.build (primaryShifts jobs) (fun a => subtractRows window.main.bitmap (pull a) holes)

def allTasks {α : Type} (jobs : List α) (check : α → Bool) : Bool :=
  (jobs.map fun job => Task.spawn (fun () => check job)).all Task.get

private theorem allTasks_eq {α : Type} (jobs : List α) (check : α → Bool) :
    allTasks jobs check = jobs.all check := by
  simp [allTasks, Task.spawn, Function.comp_def]

def jobsCheck (batches : List (List PointPatchedJob)) (window : PackedLayerWindow)
    (n : Nat) : Bool :=
  let pulls := pullTables batches.flatten window n
  let residuals := residualTables batches.flatten window pulls.get
  allTasks batches fun batch =>
    let reference := batch.head?.bind fun j => jobPrefix j.job window n
    let rows := withSharedPrefix (window.layers.take n) pulls.get residuals.get reference
    batch.all fun j => checkWithPrefix j window n pulls.get rows

theorem jobsCheck_sound {batches : List (List PointPatchedJob)} {window : PackedLayerWindow}
    {n budget : Nat} (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : jobsCheck batches window n = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ batches.flatten) {g : PositionPerm}
    (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) :
    SolvedBy budget g := by
  obtain ⟨batch, hbatch, hjob⟩ := List.mem_flatten.mp hj
  let pulls := pullTables batches.flatten window n
  let residuals := residualTables batches.flatten window pulls.get
  let reference := batch.head?.bind fun j => jobPrefix j.job window n
  have hpull (a) : pulls.get a = rowPull a⁻¹ := by
    simp only [pulls, pullTables, TranslationMemo.build_get, fastRowPull_eq]
  unfold jobsCheck at hcheck
  rw [allTasks_eq] at hcheck
  have h : checkWithPrefix certificate window n pulls.get
      (withSharedPrefix (window.layers.take n) pulls.get residuals.get reference) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hcheck batch hbatch) certificate hjob
  rw [checkWithPrefix_eq _ _ _ _ _ _ hpull] at h
  apply PointPatchedJob.check_sound hpull _ hbudget hwindow h hg hphase
  intro a
  simp only [residuals, residualTables, pulls, pullTables, TranslationMemo.build_get, packedShiftResidual]

end SharedPrefix
end Rubik.Cube.Odd.HTM
