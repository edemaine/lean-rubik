module

public import Rubik.OddHTMPairedStreamed
import Mathlib.Tactic

/-! Translate the remaining rows in the lower window using paired
lookups. Small residuals share only the middle-edge mask tables. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Streamed

open CosetBitmap FactoredPull

@[inline] def sparseRow (pull : CompactRowPull) (masks bytes : @& ByteArray)
    (row : MissingRow) : MissingRow :=
  let source := CosetBitmap.rowIndex (movedRank8 pull.corner row.corner) (movedRank8 pull.edge row.edge)
  let bits := (readLegacyIndex bytes source &&& 4095).toNat
  let covered := CosetBitmap.readRow masks bits
  { row with mask := row.mask &&& (covered ^^^ 4095) }

private theorem sparseRow_eq (a : preservedPhase) (bytes : ByteArray) (r : MissingRow) :
    sparseRow (compactRowPull a) (maskBytes (codes a).mask) bytes r =
      (compactRowPull a).subtract (toLegacy bytes) r := by
  let p := compactRowPull a
  let source := CosetBitmap.rowIndex (movedRank8 p.corner r.corner) (movedRank8 p.edge r.edge)
  let bits := CosetBitmap.readRow (toLegacy bytes) source &&& (4095 : UInt16)
  have hb : bits.toNat < 4096 := UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  have he := maskBytes_read a ⟨bits.toNat, hb⟩
  simp only [sparseRow, readLegacyIndex_eq]
  change { r with mask := r.mask &&& (CosetBitmap.readRow (maskBytes (codes a).mask) bits.toNat ^^^ 4095) } = _
  rw [show CosetBitmap.readRow (maskBytes (codes a).mask) bits.toNat =
    permuteRow (denseMiddleStep a) bits.toNat from he]
  simp only [CompactRowPull.subtract, compactRowPull, Vector.getElem_ofFn, Fin.eta, bits, source, p]

abbrev Residual := Memo × Array MissingRow

@[inline] def remainingRows (f : MissingRow → MissingRow) (rows : @& Array MissingRow) :
    Array MissingRow :=
  rows.filterMap fun row =>
    let rest := f row
    if rest.mask == 0 then none else some rest

def subtractLowerOne (prior : Residual) (c : PackedShiftCheck) : Residual :=
  if prior.2.size ≤ 8192 then
    let table := prior.1.masks.get (List.ofFn (denseMiddleStep c.shift))
    let rows := remainingRows (sparseRow (compactRowPull c.shift) table.1.val c.layer) prior.2
    (⟨prior.1.ranks, table.2⟩, rows)
  else
    let pull := prior.1.get c.shift
    (pull.2, remainingRows (subtractRow (c.layer, pull.1.val)) prior.2)

private theorem subtractLowerOne_eq (memo : Memo) (rows : Array MissingRow) (c : PackedShiftCheck) :
    (subtractLowerOne (memo, rows) c).2 = SplitWindow.subtract [legacyProbe c] rows := by
  unfold subtractLowerOne SplitWindow.subtract SharedPrefix.subtractAdaptive
  simp only [List.foldl_cons, List.foldl_nil, legacyProbe]
  split
  · have hm : (memo.masks.get (List.ofFn (denseMiddleStep c.shift))).1.val =
        maskBytes (codes c.shift).mask := (memo.masks.get _).1.property
    simp only [hm, remainingRows, sparseRow_eq]
  · simp only [(memo.get c.shift).1.property, remainingRows, subtractRow_eq,
      fresh_subtract_eq, CosetBitmap.subtractRows, fastRowPull_eq]

def subtractLower (memo : Memo) (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    Residual := checks.foldl subtractLowerOne (memo, rows)

private theorem subtractLower_eq (memo : Memo) (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    (subtractLower memo checks rows).2 = SplitWindow.subtract (checks.map legacyProbe) rows := by
  induction checks generalizing memo rows with
  | nil => rfl
  | cons c cs ih =>
    let next := subtractLowerOne (memo, rows) c
    change (subtractLower next.1 cs next.2).2 = _
    rw [ih, show next.2 = SplitWindow.subtract [legacyProbe c] rows from subtractLowerOne_eq memo rows c]
    rfl

def finishJob (lower : Window) (n budget : Nat) (memo : Memo)
    (certificate : PointPatchedJob) (remaining : Option (Array MissingRow)) : Memo × Bool :=
  if certificate.job.groups.length == n + lower.raw.layers.length then
    match remaining with
    | none => (memo, false)
    | some rows =>
      let checks := FactoredSplitWindow.probes (SplitWindow.lowerJob certificate.job n) lower.raw
      let result := subtractLower memo checks rows
      (result.1, FastPoints.checkPatch result.2 certificate.job.base budget certificate.points)
  else (memo, false)

private theorem finishJob_eq (lower : Window) (n budget : Nat) (memo : Memo)
    (certificate : PointPatchedJob) (remaining : Option (Array MissingRow)) :
    (finishJob lower n budget memo certificate remaining).2 =
      SplitWindow.finishJob lower.toLegacy n budget certificate remaining := by
  have hp (j : PackedWindowJob) :
      (FactoredSplitWindow.probes j lower.raw).map legacyProbe = j.probes lower.toLegacy := by
    rw [← probes_eq]
    simp only [FactoredSplitWindow.probes, PackedWindowJob.probes, entryShiftsThrough,
      FastPoints.preparedEntryShift_eq]
  unfold finishJob SplitWindow.finishJob
  simp only [Window.legacy_layers, List.length_map]
  split
  · rename_i h
    cases remaining <;> simp only [h, Bool.true_and, subtractLower_eq, hp]
  · rename_i h
    simp only [Bool.eq_false_iff.mpr h, Bool.false_and]

def finishJobs (lower : Window) (n budget : Nat) (memo : Memo) :
    List (PointPatchedJob × Option (Array MissingRow)) → Bool
  | [] => true
  | (c, rows) :: rest =>
    let result := finishJob lower n budget memo c rows
    result.2 && finishJobs lower n budget result.1 rest

private theorem finishJobs_eq (lower : Window) (n budget : Nat) (memo : Memo)
    (certificates : List (PointPatchedJob × Option (Array MissingRow))) :
    finishJobs lower n budget memo certificates =
      certificates.all (fun (c, rows) => SplitWindow.finishJob lower.toLegacy n budget c rows) := by
  induction certificates generalizing memo with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨job, rows⟩ := c
    simp only [finishJobs, List.all_cons, ih, finishJob_eq]

def jobsCheck (certificates : List PointPatchedJob) (budget : Nat) (upper lower : Unit → Window) : Bool :=
  let prepared := prepare certificates (upper ())
  finishJobs (lower ()) prepared.1 budget Memo.empty (StreamedUpper.decoded prepared.2)

theorem jobsCheck_eq (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → Window) :
    jobsCheck certificates budget upper lower =
      StreamedUpper.jobsCheck certificates budget (fun () => (upper ()).toLegacy)
        (fun () => (lower ()).toLegacy) := by
  simp only [jobsCheck, StreamedUpper.jobsCheck, prepare_eq, finishJobs_eq]

theorem jobsCheck_sound {certificates : List PointPatchedJob} {budget hiStart hiN loStart loN : Nat}
    (hupper : hiStart + hiN ≤ budget) (hlower : loStart + loN ≤ budget)
    (hcheck : jobsCheck certificates budget (fun () => buildWindow budget hiStart hiN)
      (fun () => buildWindow budget loStart loN) = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ certificates)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) : SolvedBy budget g := by
  rw [jobsCheck_eq] at hcheck
  simp only [buildWindow_toLegacy] at hcheck
  have hu := window_spec hupper
  have hl := window_spec hlower
  exact StreamedUpper.jobsCheck_sound hu.2.1 hu.2.2 hl.2.2 hcheck hj hg hphase

end Rubik.Cube.Odd.HTM.PairedBitmap.Streamed
