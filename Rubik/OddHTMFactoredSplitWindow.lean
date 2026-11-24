module

public import Rubik.OddHTMFactoredPull
public import Rubik.OddHTMSplitWindow
import Mathlib.Tactic

/-! Share rank and mask tables while reducing each window's residual rows.
Small residuals compute rank destinations on demand and reuse the mask table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace FactoredSplitWindow

open CosetBitmap FactoredPull

def sparseSubtract (pull : CompactRowPull) (masks layer : ByteArray) (r : MissingRow) : MissingRow :=
  let source := rowIndex (movedRank8 pull.corner r.corner) (movedRank8 pull.edge r.edge)
  let bits := (readRow layer source &&& 4095).toNat
  let covered := readRow masks bits
  { r with mask := r.mask &&& (covered ^^^ 4095) }

private theorem sparseSubtract_eq (a : preservedPhase) (layer : ByteArray) (r : MissingRow) :
    sparseSubtract (compactRowPull a) (maskBytes (codes a).mask) layer r =
      (compactRowPull a).subtract layer r := by
  let p := compactRowPull a
  let source := rowIndex (movedRank8 p.corner r.corner) (movedRank8 p.edge r.edge)
  let bits := readRow layer source &&& (4095 : UInt16)
  have hb : bits.toNat < 4096 := UInt16.and_lt_add_one (by decide : (4095 : UInt16) ≠ -1)
  have he := maskBytes_read a ⟨bits.toNat, hb⟩
  change readRow (maskBytes (codes a).mask) bits.toNat = permuteRow (denseMiddleStep a) bits.toNat at he
  change { r with mask := r.mask &&& (readRow (maskBytes (codes a).mask) bits.toNat ^^^ 4095) } = _
  rw [he]
  simp only [CompactRowPull.subtract, compactRowPull, Vector.getElem_ofFn, Fin.eta, bits, source, p]

abbrev Residual := Memo × Array MissingRow

def subtractOne (prior : Residual) (c : PackedShiftCheck) : Residual :=
  if prior.2.size ≤ 8192 then
    let masks := prior.1.masks.get (List.ofFn (denseMiddleStep c.shift))
    let pull := compactRowPull c.shift
    let rows := prior.2.filterMap fun r =>
      let rest := sparseSubtract pull masks.1.val c.layer r
      if rest.mask == 0 then none else some rest
    (⟨prior.1.ranks, masks.2⟩, rows)
  else
    let pull := prior.1.get c.shift
    (pull.2, pull.1.val.subtractRows c.layer prior.2)

private theorem subtractOne_eq (prior : Residual) (c : PackedShiftCheck) :
    (subtractOne prior c).2 = SplitWindow.subtract [c] prior.2 := by
  unfold SplitWindow.subtract SharedPrefix.subtractAdaptive
  simp only [List.foldl_cons, List.foldl_nil, subtractOne]
  split
  · simp only [(prior.1.masks.get _).1.property]
    congr 1
    funext r
    rw [← sparseSubtract_eq]
    rfl
  · simp only [(prior.1.get _).1.property, fresh_subtractRows_eq, fastRowPull_eq]

def subtract (memo : Memo) (checks : List PackedShiftCheck) (rows : Array MissingRow) : Residual :=
  checks.foldl subtractOne (memo, rows)

private theorem subtract_eq (memo : Memo) (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    (subtract memo checks rows).2 = SplitWindow.subtract checks rows := by
  induction checks generalizing memo rows with
  | nil => rfl
  | cons c checks ih =>
    let next := subtractOne (memo, rows) c
    change (subtract next.1 checks next.2).2 = _
    rw [ih, show next.2 = SplitWindow.subtract [c] rows from subtractOne_eq (memo, rows) c]
    rfl

/-- Compute the base coordinates once for all entries of one job. -/
def probes (job : PackedWindowJob) (window : PackedLayerWindow) : List PackedShiftCheck :=
  let shift := FastPoints.preparedEntryShift job.base
  (window.layers.zip job.groups).flatMap fun (layer, words) =>
    (words.filterMap fun w => if w.length ≤ layer.entryDepth then shift w else none).map
      fun a => ⟨layer.bitmap, a, layer.entryDepth, layer.radius⟩

private theorem probes_eq (job : PackedWindowJob) (window : PackedLayerWindow) :
    probes job window = job.probes window := by
  simp only [probes, PackedWindowJob.probes, entryShiftsThrough, FastPoints.preparedEntryShift_eq]

def prepareJob (upper : PackedLayerWindow) (holes : Array MissingRow)
    (memo : Memo) (certificate : PointPatchedJob) : Memo × Option (Array MissingRow) :=
  let j := certificate.job
  if j.base.length ≤ upper.main.entryDepth ∧ j.primary.length ≤ upper.main.entryDepth then
    match entryShift j.base j.primary with
    | none => (memo, none)
    | some a =>
      let pull := memo.get a
      let result := subtract pull.2 (probes j upper) (pull.1.val.subtractRows upper.main.bitmap holes)
      (result.1, some result.2)
  else (memo, none)

private theorem prepareJob_eq (upper : PackedLayerWindow) (holes : Array MissingRow)
    (memo : Memo) (certificate : PointPatchedJob) :
    (prepareJob upper holes memo certificate).2 = SplitWindow.prepareJob upper holes certificate := by
  unfold prepareJob SplitWindow.prepareJob
  dsimp only
  split
  · cases ha : entryShift certificate.job.base certificate.job.primary with
    | none => rfl
    | some a =>
      simp only [Option.map_some, subtract_eq, probes_eq, (memo.get a).1.property, fresh_subtractRows_eq,
        packedShiftResidual, fastRowPull_eq]
  · rfl

def prepareJobs (upper : PackedLayerWindow) (holes : Array MissingRow) (memo : Memo) :
    List PointPatchedJob → List (PointPatchedJob × Option (Array MissingRow))
  | [] => []
  | c :: cs =>
    let result := prepareJob upper holes memo c
    (c, result.2) :: prepareJobs upper holes result.1 cs

private theorem prepareJobs_eq (upper : PackedLayerWindow) (holes : Array MissingRow)
    (memo : Memo) (certificates : List PointPatchedJob) :
    prepareJobs upper holes memo certificates =
      certificates.map (fun c => (c, SplitWindow.prepareJob upper holes c)) := by
  induction certificates generalizing memo with
  | nil => rfl
  | cons c cs ih => simp only [prepareJobs, List.map_cons, ih, prepareJob_eq]

@[noinline] def prepare (certificates : List PointPatchedJob) (upper : PackedLayerWindow) :
    SplitWindow.Prepared :=
  (upper.layers.length, prepareJobs upper (missingRows upper.main.bitmap) Memo.empty certificates)

def finishJob (lower : PackedLayerWindow) (n budget : Nat) (memo : Memo)
    (certificate : PointPatchedJob) (remaining : Option (Array MissingRow)) : Memo × Bool :=
  if certificate.job.groups.length == n + lower.layers.length then
    match remaining with
    | none => (memo, false)
    | some rows =>
      let result := subtract memo (probes (SplitWindow.lowerJob certificate.job n) lower) rows
      (result.1, FastPoints.checkPatch result.2 certificate.job.base budget certificate.points)
  else (memo, false)

private theorem finishJob_eq (lower : PackedLayerWindow) (n budget : Nat) (memo : Memo)
    (certificate : PointPatchedJob) (remaining : Option (Array MissingRow)) :
    (finishJob lower n budget memo certificate remaining).2 =
      SplitWindow.finishJob lower n budget certificate remaining := by
  unfold finishJob SplitWindow.finishJob
  split
  · rename_i h
    simp only [h, Bool.true_and]
    cases remaining <;> simp [subtract_eq, probes_eq]
  · rename_i h
    have he := Bool.eq_false_iff.mpr h
    simp only [he, Bool.false_and]

def finishJobs (lower : PackedLayerWindow) (n budget : Nat) (memo : Memo) :
    List (PointPatchedJob × Option (Array MissingRow)) → Bool
  | [] => true
  | (c, rows) :: rest =>
    let result := finishJob lower n budget memo c rows
    result.2 && finishJobs lower n budget result.1 rest

private theorem finishJobs_eq (lower : PackedLayerWindow) (n budget : Nat) (memo : Memo)
    (certificates : List (PointPatchedJob × Option (Array MissingRow))) :
    finishJobs lower n budget memo certificates =
      certificates.all (fun (c, rows) => SplitWindow.finishJob lower n budget c rows) := by
  induction certificates generalizing memo with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨job, rows⟩ := c
    simp only [finishJobs, List.all_cons, ih, finishJob_eq]

/-- Cache translations within each stage and release all stage tables between windows. -/
def jobsCheck (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → PackedLayerWindow) : Bool :=
  let prepared := prepare certificates (upper ())
  finishJobs (lower ()) prepared.1 budget Memo.empty prepared.2

theorem jobsCheck_eq (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → PackedLayerWindow) :
    jobsCheck certificates budget upper lower = SplitWindow.jobsCheck certificates budget upper lower := by
  simp only [jobsCheck, SplitWindow.jobsCheck, prepare, SplitWindow.prepare, prepareJobs_eq, finishJobs_eq]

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

end FactoredSplitWindow
end Rubik.Cube.Odd.HTM
