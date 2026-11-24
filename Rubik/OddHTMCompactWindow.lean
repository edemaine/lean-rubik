module

public import Rubik.OddHTMPackedWindow
import Mathlib.Tactic

/-! Sparse residual rows only need the images of the three coordinate
permutations. Compute row indices on demand for the remaining probes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

structure CompactRowPull where
  corner : Vector Nat 8
  edge : Vector Nat 8
  middle : Vector (Fin 12) 12

def compactRowPull (a : preservedPhase) : CompactRowPull :=
  ⟨Vector.ofFn fun i => (phaseCornerIndex.permCongr (markedPermutation a 3 .y) i).val,
    Vector.ofFn fun i => (phaseEdgeIndex.permCongr (markedPermutation a 2 .y) i).val,
    Vector.ofFn (denseMiddleStep a)⟩

def CompactRowPull.subtract (pull : @& CompactRowPull) (layer : @& ByteArray)
    (r : MissingRow) : MissingRow :=
  let source := rowIndex (movedRank8 pull.corner r.corner) (movedRank8 pull.edge r.edge)
  let bits := (readRow layer source &&& 4095).toNat
  let covered := permuteRow (fun i => pull.middle[i.val]) bits
  { r with mask := r.mask &&& (covered ^^^ 4095) }

private theorem permuteRow_table (middle : Fin 12 → Fin 12) (bits : UInt16) :
    (Vector.ofFn fun m : Fin 4096 => permuteRow middle m.val)[(bits &&& 4095).toNat]! =
      permuteRow middle (bits &&& 4095).toNat := by
  have hb : (bits &&& (4095 : UInt16)).toNat < 4096 :=
    UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  let table := Vector.ofFn fun m : Fin 4096 => permuteRow middle m.val
  change table[(bits &&& 4095).toNat]! = _
  rw [getElem!_pos table _ hb]
  simp only [table, Vector.getElem_ofFn]

theorem compactRowPull_subtract_eq (a : preservedPhase) (layer : ByteArray) (r : MissingRow) :
    (compactRowPull a).subtract layer r = subtractRow layer (rowPull a⁻¹) r := by
  let pull := compactRowPull a
  have hsource : rowIndex (movedRank8 pull.corner r.corner) (movedRank8 pull.edge r.edge) =
      (rowPull a⁻¹).sourceRow r.corner r.edge := by
    rw [rowPull_formula]
    simp only [pull, compactRowPull, RowPull.sourceRow, rowIndex, inv_inv, Vector.getElem_ofFn,
      Fin.eta, movedRank8_congr, denseCornerStep, denseEdgeStep, cornerRankEquiv, edgeRankEquiv]
    rfl
  have hbits (bits : UInt16) : permuteRow (fun i => pull.middle[i.val]) (bits &&& 4095).toNat =
      (rowPull a⁻¹).bits bits := by
    rw [rowPull_formula]
    simp only [pull, compactRowPull, RowPull.bits, inv_inv, Vector.getElem_ofFn, Fin.eta]
    exact (permuteRow_table (denseMiddleStep a) bits).symm
  change { r with mask := r.mask &&& (permuteRow (fun i => pull.middle[i.val])
      (readRow layer (rowIndex (movedRank8 pull.corner r.corner)
        (movedRank8 pull.edge r.edge)) &&& 4095).toNat ^^^ 4095) } = _
  rw [hsource, hbits]
  rfl

def checkCompactShifts (rows : Array MissingRow) (pull : preservedPhase → CompactRowPull)
    (checks : List PackedShiftCheck) : Bool :=
  let prepared := checks.map fun c => (c.layer, pull c.shift)
  rows.all fun r => (prepared.foldl (fun residual (layer, table) =>
    if residual.mask == 0 then residual else table.subtract layer residual) r).mask == 0

theorem checkCompactShifts_eq (rows : Array MissingRow) (pull : preservedPhase → CompactRowPull)
    (hpull : ∀ a, pull a = compactRowPull a) (checks : List PackedShiftCheck) :
    checkCompactShifts rows pull checks = checkPackedShifts rows (fun a => rowPull a⁻¹) checks := by
  simp only [checkCompactShifts, checkPackedShifts, residualRowsCovered, List.foldl_map, hpull,
    compactRowPull_subtract_eq]

def packedWindowJobsCheckCompact (jobs : List PackedWindowJob) (window : PackedLayerWindow) : Bool :=
  let primary := jobs.filterMap fun job => entryShift job.base job.primary
  let probes := jobs.flatMap fun job => (job.probes window).map PackedShiftCheck.shift
  let pulls := TranslationMemo.build probes compactRowPull
  let holes := missingRows window.main.bitmap
  let residuals := TranslationMemo.build primary (packedShiftResidual window.main.bitmap holes)
  jobs.all fun job =>
    job.groups.length == window.layers.length &&
    job.base.length ≤ window.main.entryDepth && job.primary.length ≤ window.main.entryDepth &&
    match entryShift job.base job.primary with
    | none => false
    | some a => checkCompactShifts (residuals.get a) pulls.get (job.probes window)

theorem packedWindowJobsCheckCompact_eq (jobs : List PackedWindowJob) (window : PackedLayerWindow) :
    packedWindowJobsCheckCompact jobs window = packedWindowJobsCheck jobs window := by
  simp only [packedWindowJobsCheckCompact, packedWindowJobsCheck, PackedWindowJob.check,
    checkCompactShifts_eq _ _ (TranslationMemo.build_get _ _), TranslationMemo.build_get,
    packedShiftResidual]
  simp only [checkPackedShifts, fastRowPull_eq, TranslationMemo.build_get]
  rfl

end Rubik.Cube.Odd.HTM
