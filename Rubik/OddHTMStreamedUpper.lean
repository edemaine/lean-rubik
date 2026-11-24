module

public import Rubik.OddHTMFactoredSplitWindow
import Mathlib.Tactic

/-! Scan an upper phase-two window a corner at a time. Each worker shares
the scan across the jobs, applies their compiled translations, and retains
only the rows needed by the lower window. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace StreamedUpper

open CosetBitmap FactoredPull

abbrev Rows := PackedResidual.Rows
abbrev Shifts := List (ByteArray × Pull)
abbrev Plans := List (PointPatchedJob × Option Shifts)
abbrev PreparedRows := List (PointPatchedJob × Option PackedResidual.Rows)

def compileShifts (memo : Memo) : List PackedShiftCheck → Memo × Shifts
  | [] => (memo, [])
  | probe :: probes =>
    let (pull, memo) := memo.get probe.shift
    let (memo, rest) := compileShifts memo probes
    (memo, (probe.layer, pull.val) :: rest)

private theorem compileShifts_eq (memo : Memo) (probes : List PackedShiftCheck) :
    (compileShifts memo probes).2 = probes.map (fun p => (p.layer, fresh p.shift)) := by
  induction probes generalizing memo with
  | nil => rfl
  | cons p ps ih => simp only [compileShifts, List.map_cons, (memo.get p.shift).1.property, ih]

def compilePlan (upper : PackedLayerWindow) (memo : Memo) (c : PointPatchedJob) :
    Memo × Option Shifts :=
  let j := c.job
  if j.base.length ≤ upper.main.entryDepth ∧ j.primary.length ≤ upper.main.entryDepth then
    match entryShift j.base j.primary with
    | none => (memo, none)
    | some a =>
      let (pull, memo) := memo.get a
      let (memo, probes) := compileShifts memo (FactoredSplitWindow.probes j upper)
      (memo, some ((upper.main.bitmap, pull.val) :: probes))
  else (memo, none)

def compilePlans (upper : PackedLayerWindow) (memo : Memo) : List PointPatchedJob → Plans
  | [] => []
  | c :: cs =>
    let (memo, plan) := compilePlan upper memo c
    (c, plan) :: compilePlans upper memo cs

def subtract (shift : ByteArray × Pull) (rows : Rows) : Rows :=
  PackedResidual.subtract (shift.2.subtract shift.1) rows

def applyShifts : Shifts → Rows → Rows
  | [], rows => rows
  | shift :: shifts, rows =>
    if rows.isEmpty then rows else applyShifts shifts (subtract shift rows)

private theorem subtract_append (shift : ByteArray × Pull) (a b : Rows) :
    subtract shift (a ++ b) = subtract shift a ++ subtract shift b := by
  unfold subtract PackedResidual.subtract
  exact Array.filterMap_append (by simp)

private theorem applyShifts_eq_foldl (shifts : Shifts) (rows : Rows) :
    applyShifts shifts rows = shifts.foldl (fun rest s => subtract s rest) rows := by
  induction shifts generalizing rows with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShifts, List.foldl_cons]
    split
    · rename_i h
      have he : rows = #[] := Array.isEmpty_iff.mp h
      subst rows
      have hfold (xs : Shifts) : xs.foldl (fun rest s => subtract s rest) #[] = #[] := by
        induction xs with
        | nil => rfl
        | cons x ys ih =>
          simpa only [List.foldl_cons, subtract, PackedResidual.subtract, Array.filterMap_empty] using ih
      simpa only [subtract, PackedResidual.subtract, Array.filterMap_empty] using (hfold ss).symm
    · exact ih _

private theorem applyShifts_cons (s : ByteArray × Pull) (ss : Shifts) (rows : Rows) :
    applyShifts (s :: ss) rows = applyShifts ss (subtract s rows) := by
  simp only [applyShifts_eq_foldl, List.foldl_cons]

private theorem applyShifts_append (shifts : Shifts) (a b : Rows) :
    applyShifts shifts (a ++ b) = applyShifts shifts a ++ applyShifts shifts b := by
  simp only [applyShifts_eq_foldl]
  induction shifts generalizing a b with
  | nil => rfl
  | cons s ss ih => simp only [List.foldl_cons, subtract_append, ih]

private theorem subtract_fresh (a : preservedPhase) (bytes : ByteArray) (rows : Array MissingRow) :
    subtract (bytes, fresh a) (rows.map PackedResidual.encode) =
      (subtractRows bytes (rowPull a⁻¹) rows).map PackedResidual.encode := by
  simp only [subtract, PackedResidual.subtract_eq, fresh_subtract_eq, subtractRows]

private theorem subtract_adaptive (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    SplitWindow.subtract checks rows = subtractPackedShifts checks rows fun a => rowPull a⁻¹ := by
  unfold SplitWindow.subtract SharedPrefix.subtractAdaptive subtractPackedShifts
  apply congrArg (fun step => List.foldl step rows checks)
  funext prior c
  split
  · simp only [subtractRows, compactRowPull_subtract_eq]
  · simp only [fastRowPull_eq]

private theorem applyShifts_probes (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    applyShifts (checks.map fun p => (p.layer, fresh p.shift)) (rows.map PackedResidual.encode) =
      (SplitWindow.subtract checks rows).map PackedResidual.encode := by
  simp only [applyShifts_eq_foldl, subtract_adaptive, subtractPackedShifts, List.foldl_map]
  induction checks generalizing rows with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons, subtract_fresh, ih]

private theorem probes_eq (j : PackedWindowJob) (upper : PackedLayerWindow) :
    FactoredSplitWindow.probes j upper = j.probes upper := by
  simp only [FactoredSplitWindow.probes, PackedWindowJob.probes, entryShiftsThrough,
    FastPoints.preparedEntryShift_eq]

private theorem compilePlan_correct (upper : PackedLayerWindow) (memo : Memo)
    (c : PointPatchedJob) (rows : Array MissingRow) :
    ((compilePlan upper memo c).2.map fun ss =>
      (applyShifts ss (rows.map PackedResidual.encode)).map PackedResidual.decode) =
      SplitWindow.prepareJob upper rows c := by
  unfold compilePlan SplitWindow.prepareJob
  dsimp only
  split
  · cases ha : entryShift c.job.base c.job.primary with
    | none => rfl
    | some a =>
      simp only [Option.map_some, compileShifts_eq, probes_eq, (memo.get a).1.property,
        applyShifts_cons, subtract_fresh, applyShifts_probes, PackedResidual.unpack,
        packedShiftResidual, fastRowPull_eq]
  · rfl

def applyPlans (plans : Plans) (rows : Rows) : PreparedRows :=
  plans.map fun (c, shifts) => (c, shifts.map (fun ss => applyShifts ss rows))

def appendResults (a b : PreparedRows) : PreparedRows :=
  a.zipWith (fun (c, r) (_, s) => (c, r.bind (fun rows => s.map (rows ++ ·)))) b

private theorem append_applyPlans (plans : Plans) (a b : Rows) :
    appendResults (applyPlans plans a) (applyPlans plans b) = applyPlans plans (a ++ b) := by
  induction plans with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c, shifts⟩ := p
    change (c, (shifts.map (fun ss => applyShifts ss a)).bind (fun rows =>
      (shifts.map (fun ss => applyShifts ss b)).map (rows ++ ·))) ::
      appendResults (applyPlans ps a) (applyPlans ps b) =
      (c, shifts.map (fun ss => applyShifts ss (a ++ b))) :: applyPlans ps (a ++ b)
    rw [ih]
    cases shifts <;>
      simp only [Option.map_some, Option.map_none, Option.bind_none, Option.bind_some, applyShifts_append]

def decoded (rows : PreparedRows) : List (PointPatchedJob × Option (Array MissingRow)) :=
  rows.map fun (c, remaining) => (c, remaining.map (Array.map PackedResidual.decode))

private theorem decoded_applyPlans (upper : PackedLayerWindow) (memo : Memo)
    (certificates : List PointPatchedJob) (rows : Array MissingRow) :
    decoded (applyPlans (compilePlans upper memo certificates) (rows.map PackedResidual.encode)) =
      certificates.map (fun c => (c, SplitWindow.prepareJob upper rows c)) := by
  induction certificates generalizing memo with
  | nil => rfl
  | cons c cs ih =>
    have ht := ih (compilePlan upper memo c).1
    simp only [decoded, applyPlans] at ht
    simp only [compilePlans, applyPlans, decoded, List.map_cons, Option.map_map, Function.comp_def,
      compilePlan_correct, ht]

def rowsAt (bytes : ByteArray) (corner : Fin 40320) : Rows :=
  PackedResidual.collectEdges bytes corner 40320 le_rfl #[]

private theorem collectEdges_append (bytes : ByteArray) (corner : Fin 40320)
    (n : Nat) (hn : n ≤ 40320) (rows : Rows) :
    PackedResidual.collectEdges bytes corner n hn rows =
      rows ++ PackedResidual.collectEdges bytes corner n hn #[] := by
  induction n with
  | zero => simp [PackedResidual.collectEdges]
  | succ n ih =>
    let mask := missingRowMask bytes corner ⟨n, hn⟩
    let entry := PackedResidual.encode ⟨corner, ⟨n, hn⟩, mask⟩
    let start := PackedResidual.collectEdges bytes corner n (Nat.le_of_succ_le hn) rows
    let tail := PackedResidual.collectEdges bytes corner n (Nat.le_of_succ_le hn) #[]
    simp only [PackedResidual.collectEdges, Nat.fold_succ]
    change (if mask == 0 then start else start.push entry) =
      rows ++ (if mask == 0 then tail else tail.push entry)
    rw [show start = rows ++ tail from ih _]
    by_cases hm : mask == 0
    · simp only [ite_eq_left hm]
    · simp only [ite_eq_right hm]
      exact Array.append_push.symm

private def rangeRows (bytes : ByteArray) (first count : Nat) (h : first + count ≤ 40320) : Rows :=
  count.fold (fun i _ rows => rows ++ rowsAt bytes ⟨first + i, by omega⟩) #[]

private theorem collect_split (bytes : ByteArray) (first count : Nat) (h : first + count ≤ 40320) :
    PackedResidual.collect bytes (first + count) h =
      PackedResidual.collect bytes first (by omega) ++ rangeRows bytes first count h := by
  induction count with
  | zero => simp [rangeRows]
  | succ n ih =>
    have hstep : PackedResidual.collect bytes (first + n + 1) (by omega) =
        PackedResidual.collect bytes (first + n) (by omega) ++
          rowsAt bytes ⟨first + n, by omega⟩ := by
      simp only [PackedResidual.collect, Nat.fold_succ]
      exact collectEdges_append bytes _ 40320 le_rfl _
    change PackedResidual.collect bytes (first + n + 1) h = _
    rw [hstep, ih (by omega)]
    simp only [rangeRows, Nat.fold_succ, Array.append_assoc]

def runBlock (bytes : ByteArray) (plans : Plans) (first count : Nat)
    (h : first + count ≤ 40320) : PreparedRows :=
  count.fold (fun i _ acc => appendResults acc (applyPlans plans (rowsAt bytes ⟨first + i, by omega⟩)))
    (applyPlans plans #[])

private theorem runBlock_eq (bytes : ByteArray) (plans : Plans) (first count : Nat)
    (h : first + count ≤ 40320) :
    runBlock bytes plans first count h = applyPlans plans (rangeRows bytes first count h) := by
  induction count with
  | zero => simp [runBlock, rangeRows]
  | succ n ih =>
    simp only [runBlock, rangeRows, Nat.fold_succ]
    change appendResults (runBlock bytes plans first n (by omega))
        (applyPlans plans (rowsAt bytes ⟨first + n, h⟩)) =
      applyPlans plans (rangeRows bytes first n (by omega) ++ rowsAt bytes ⟨first + n, h⟩)
    rw [ih, append_applyPlans]

def runBlocks (bytes : ByteArray) (plans : Plans) : PreparedRows :=
  let tasks := Vector.ofFn fun b : Fin 8 =>
    Task.spawn fun () => runBlock bytes plans (b.val * 5040) 5040 (by have := b.isLt; omega)
  (8 : Nat).fold (fun i _ acc => appendResults acc tasks[i].get) (applyPlans plans #[])

private theorem runBlocks_eq (bytes : ByteArray) (plans : Plans) :
    runBlocks bytes plans = applyPlans plans (PackedResidual.missing bytes) := by
  let tasks := Vector.ofFn fun b : Fin 8 =>
    Task.spawn fun () => runBlock bytes plans (b.val * 5040) 5040 (by have := b.isLt; omega)
  have hfold (n : Nat) (hn : n ≤ 8) :
      n.fold (fun i hi acc => appendResults acc (tasks[i]'(hi.trans_le hn)).get)
          (applyPlans plans #[]) =
        applyPlans plans (PackedResidual.collect bytes (n * 5040) (by omega)) := by
    induction n with
    | zero => simp [PackedResidual.collect]
    | succ n ih =>
      simp only [Nat.fold_succ]
      rw [show (tasks[n]'hn).get = runBlock bytes plans (n * 5040) 5040 (by omega) by
        simp only [tasks, Vector.getElem_ofFn, Task.spawn]]
      rw [ih (Nat.le_of_succ_le hn), runBlock_eq, append_applyPlans, ← collect_split]
      simp only [Nat.succ_mul]
  exact hfold 8 le_rfl

/-- Compile the upper translations once and scan its largest bitmap in eight
corner blocks. Only the merged residuals survive the upper window. -/
@[noinline] def prepare (certificates : List PointPatchedJob) (upper : PackedLayerWindow) :
    Nat × PreparedRows :=
  (upper.layers.length, runBlocks upper.main.bitmap (compilePlans upper Memo.empty certificates))

theorem prepare_eq (certificates : List PointPatchedJob) (upper : PackedLayerWindow) :
    ((prepare certificates upper).1, decoded (prepare certificates upper).2) =
      SplitWindow.prepare certificates upper := by
  simp only [prepare, SplitWindow.prepare, runBlocks_eq, PackedResidual.missing_eq, decoded_applyPlans]

def jobsCheck (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → PackedLayerWindow) : Bool :=
  let (n, rows) := prepare certificates (upper ())
  let window := lower ()
  (decoded rows).all fun (c, remaining) => SplitWindow.finishJob window n budget c remaining

theorem jobsCheck_eq (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → PackedLayerWindow) :
    jobsCheck certificates budget upper lower = SplitWindow.jobsCheck certificates budget upper lower := by
  unfold jobsCheck SplitWindow.jobsCheck
  exact congrArg (fun out : SplitWindow.Prepared =>
      out.2.all fun (c, remaining) => SplitWindow.finishJob (lower ()) out.1 budget c remaining)
    (prepare_eq certificates (upper ()))

theorem jobsCheck_sound {certificates : List PointPatchedJob} {budget : Nat}
    {upper lower : Unit → PackedLayerWindow}
    (hbudget : (upper ()).main.entryDepth + (upper ()).main.radius = budget)
    (hupper : ∀ layer ∈ (upper ()).layers, layer.valid budget)
    (hlower : ∀ layer ∈ (lower ()).layers, layer.valid budget)
    (hcheck : jobsCheck certificates budget upper lower = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ certificates)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) : SolvedBy budget g := by
  rw [jobsCheck_eq] at hcheck
  exact SplitWindow.jobsCheck_sound hbudget hupper hlower hcheck hj hg hphase

end StreamedUpper
end Rubik.Cube.Odd.HTM
