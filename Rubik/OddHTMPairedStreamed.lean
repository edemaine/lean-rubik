module

public import Rubik.OddHTMPairedWindow
public import Rubik.OddHTMStreamedUpper
import Mathlib.Tactic

/-! Run the upper certificate pass directly on paired rows. The lower
checker receives the same packed residuals as the original streamed pass. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap
namespace Streamed

open CosetBitmap FactoredPull
open StreamedUpper (Rows Shifts Plans PreparedRows appendResults)

private def legacyShift (s : ByteArray × Pull) : ByteArray × Pull :=
  (toLegacy s.1, s.2)

def legacyProbe (p : PackedShiftCheck) : PackedShiftCheck :=
  { p with layer := toLegacy p.layer }

theorem probes_eq (j : PackedWindowJob) (upper : Window) :
    FactoredSplitWindow.probes j upper.toLegacy =
      (FactoredSplitWindow.probes j upper.raw).map legacyProbe := by
  simp only [FactoredSplitWindow.probes, Window.legacy_layers, List.zip_map_left,
    List.flatMap_map, List.map_flatMap, Function.comp_def, List.map_map]
  rfl

private theorem compileShifts_eq (memo : Memo) (checks : List PackedShiftCheck) :
    StreamedUpper.compileShifts memo (checks.map legacyProbe) =
      let result := StreamedUpper.compileShifts memo checks
      (result.1, result.2.map legacyShift) := by
  induction checks generalizing memo with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, StreamedUpper.compileShifts, legacyProbe, ih, legacyShift]

private theorem compilePlan_eq (upper : Window) (memo : Memo) (c : PointPatchedJob) :
    StreamedUpper.compilePlan upper.toLegacy memo c =
      let result := StreamedUpper.compilePlan upper.raw memo c
      (result.1, result.2.map (List.map legacyShift)) := by
  have hd : upper.toLegacy.main.entryDepth = upper.raw.main.entryDepth := rfl
  unfold StreamedUpper.compilePlan
  simp only [hd]
  split
  · cases entryShift c.job.base c.job.primary with
    | none => simp only [Option.map_none]
    | some a =>
      simp only [probes_eq, compileShifts_eq, Option.map_some, List.map_cons, legacyShift]
      rfl
  · rfl

private def legacyPlan (p : PointPatchedJob × Option Shifts) :
    PointPatchedJob × Option Shifts :=
  (p.1, p.2.map (List.map legacyShift))

private theorem compilePlans_eq (upper : Window) (memo : Memo) (cs : List PointPatchedJob) :
    StreamedUpper.compilePlans upper.toLegacy memo cs =
      (StreamedUpper.compilePlans upper.raw memo cs).map legacyPlan := by
  induction cs generalizing memo with
  | nil => rfl
  | cons c cs ih =>
    simp only [StreamedUpper.compilePlans, compilePlan_eq, List.map_cons, legacyPlan, ih]

@[inline] def subtractRow (shift : ByteArray × Pull) (row : MissingRow) : MissingRow :=
  let c := (CosetBitmap.readRow shift.2.corner row.corner.val).toNat
  let e := (CosetBitmap.readRow shift.2.edge row.edge.val).toNat
  let bits := readLegacyIndex shift.1 (CosetBitmap.rowIndex c e) &&& 4095
  let covered := CosetBitmap.readRow shift.2.mask bits.toNat
  { row with mask := row.mask &&& (covered ^^^ 4095) }

theorem subtractRow_eq (bytes : ByteArray) (pull : Pull) (row : MissingRow) :
    subtractRow (bytes, pull) row = pull.subtract (toLegacy bytes) row := by
  simp only [subtractRow, Pull.subtract, readLegacyIndex_eq]

@[inline] def subtract (shift : ByteArray × Pull) (rows : Rows) : Rows :=
  PackedResidual.subtract (subtractRow shift) rows

private theorem subtract_eq (shift : ByteArray × Pull) (rows : Rows) :
    subtract shift rows = StreamedUpper.subtract (legacyShift shift) rows := by
  obtain ⟨bytes, pull⟩ := shift
  simp only [subtract, StreamedUpper.subtract, legacyShift]
  apply congrArg (fun f => PackedResidual.subtract f rows)
  funext row
  exact subtractRow_eq bytes pull row

def applyShifts : Shifts → Rows → Rows
  | [], rows => rows
  | shift :: shifts, rows =>
    if rows.isEmpty then rows else applyShifts shifts (subtract shift rows)

private theorem applyShifts_eq (shifts : Shifts) (rows : Rows) :
    applyShifts shifts rows = StreamedUpper.applyShifts (shifts.map legacyShift) rows := by
  induction shifts generalizing rows with
  | nil => rfl
  | cons s ss ih =>
    simp only [applyShifts, List.map_cons, StreamedUpper.applyShifts, subtract_eq, ih]

def applyPlans (plans : Plans) (rows : Rows) : PreparedRows :=
  plans.map fun (c, shifts) => (c, shifts.map (fun ss => applyShifts ss rows))

private theorem applyPlans_eq (plans : Plans) (rows : Rows) :
    applyPlans plans rows = StreamedUpper.applyPlans (plans.map legacyPlan) rows := by
  simp only [applyPlans, StreamedUpper.applyPlans, List.map_map, Function.comp_def]
  congr 1
  funext p
  obtain ⟨c, ss⟩ := p
  simp only [legacyPlan, Option.map_map, Function.comp_def, applyShifts_eq]

def rowsAt (bytes : @& ByteArray) (corner : Fin 40320) : Rows :=
  (40320 : Nat).fold (fun i hi rows =>
    let edge : Fin 40320 := ⟨i, hi⟩
    let mask := missingLegacyRow bytes corner edge
    if mask == 0 then rows else rows.push (PackedResidual.encode ⟨corner, edge, mask⟩)) #[]

private theorem rowsAt_eq (bytes : ByteArray) (corner : Fin 40320) :
    rowsAt bytes corner = StreamedUpper.rowsAt (toLegacy bytes) corner := by
  simp only [rowsAt, StreamedUpper.rowsAt, PackedResidual.collectEdges, missingLegacyRow_eq]

def runBlock (bytes : ByteArray) (plans : Plans) (first count : Nat)
    (h : first + count ≤ 40320) : PreparedRows :=
  count.fold (fun i _ acc => appendResults acc (applyPlans plans (rowsAt bytes ⟨first + i, by omega⟩)))
    (applyPlans plans #[])

private theorem runBlock_eq (bytes : ByteArray) (plans : Plans) (first count : Nat)
    (h : first + count ≤ 40320) :
    runBlock bytes plans first count h =
      StreamedUpper.runBlock (toLegacy bytes) (plans.map legacyPlan) first count h := by
  simp only [runBlock, StreamedUpper.runBlock, applyPlans_eq, rowsAt_eq]

def runBlocks (bytes : ByteArray) (plans : Plans) : PreparedRows :=
  let tasks := Vector.ofFn fun b : Fin 8 =>
    Task.spawn fun () => runBlock bytes plans (b.val * 5040) 5040 (by have := b.isLt; omega)
  (8 : Nat).fold (fun i _ acc => appendResults acc tasks[i].get) (applyPlans plans #[])

private theorem runBlocks_eq (bytes : ByteArray) (plans : Plans) :
    runBlocks bytes plans = StreamedUpper.runBlocks (toLegacy bytes) (plans.map legacyPlan) := by
  simp only [runBlocks, StreamedUpper.runBlocks, runBlock_eq, applyPlans_eq]

@[noinline] def prepare (certificates : List PointPatchedJob) (upper : Window) : Nat × PreparedRows :=
  (upper.raw.layers.length,
    runBlocks upper.raw.main.bitmap (StreamedUpper.compilePlans upper.raw Memo.empty certificates))

theorem prepare_eq (certificates : List PointPatchedJob) (upper : Window) :
    prepare certificates upper = StreamedUpper.prepare certificates upper.toLegacy := by
  simp only [prepare, StreamedUpper.prepare, runBlocks_eq, Window.legacy_layers, List.length_map,
    compilePlans_eq]
  rfl

end Streamed
end Rubik.Cube.Odd.HTM.PairedBitmap
