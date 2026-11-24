module

public import Rubik.OddHTMPackedWindow
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Once the translated layers leave few positions, check individual
entry words by their phase-two coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def checkPointPatch (rows : Array MissingRow) (shifts : List preservedPhase) : Bool :=
  let points := Std.HashSet.ofList (shifts.map fun a => rowCoords a⁻¹)
  rows.all fun r => (List.finRange 12).all fun m =>
    !r.mask.toNat.testBit m.val || points.contains (r.corner, r.edge, m)

theorem checkPointPatch_sound {rows : Array MissingRow} {shifts : List preservedPhase}
    (hcheck : checkPointPatch rows shifts = true) {q : DensePhaseTwo}
    (hq : PackedRowMember q rows) : ∃ a ∈ shifts, rowCoords a⁻¹ = q := by
  obtain ⟨r, hr, hc, he, hm⟩ := hq
  unfold checkPointPatch at hcheck
  have h := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp hcheck r hr) q.2.2
    (List.mem_finRange q.2.2)
  simp only [hm, Bool.not_true, Bool.false_or, hc, he, Prod.eta,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  exact List.mem_map.mp h

def subtractPackedShifts (checks : List PackedShiftCheck) (rows : Array MissingRow)
    (pull : preservedPhase → RowPull) : Array MissingRow :=
  checks.foldl (fun prior c => subtractRows c.layer (pull c.shift) prior) rows

theorem packedRowMember_afterShifts {q : DensePhaseTwo} (checks : List PackedShiftCheck)
    (rows : Array MissingRow) (pull : preservedPhase → RowPull)
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hrows : PackedRowMember q rows)
    (hmiss : ∀ c ∈ checks, rowMarked c.layer (denseStep c.shift q) = false) :
    PackedRowMember q (subtractPackedShifts checks rows pull) := by
  unfold subtractPackedShifts
  apply List.foldlRecOn (motive := PackedRowMember q)
  · exact hrows
  · intro prior hprior c hc
    rw [hpull]
    exact packedRowMember_subtractRows.mpr ⟨hprior, hmiss c hc⟩

set_option maxHeartbeats 1000000 in
theorem checkPackedShiftsWithPoints_sound {layer : ByteArray} {primary : preservedPhase}
    {checks : List PackedShiftCheck} {points : List preservedPhase} {p : PositionPerm}
    {depth radius : Nat} {pull : preservedPhase → RowPull}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hbase : CosetHit p depth (1 : preservedPhase).val)
    (hprimary : CosetHit p depth primary.val)
    (hball : RowSound 1 radius layer)
    (hvalid : ∀ c ∈ checks, c.sound p (depth + radius))
    (hpoints : ∀ a ∈ points, CosetHit p (depth + radius) a.val)
    (hcheck : checkPointPatch (subtractPackedShifts checks
      (packedShiftResidual layer (missingRows layer) primary) pull) points = true)
    (g : preservedPhase) : CosetHit p (depth + radius) g.val := by
  let q := rowCoords g⁻¹
  by_cases h0 : rowMarked layer q = true
  · exact cosetHit_of_translated_ball hbase (hball _ (by simpa only [one_mul, q] using h0))
  have hstep (a : preservedPhase) : denseStep a q = rowCoords (a * g⁻¹) := denseStep_correct _ _
  by_cases h1 : rowMarked layer (denseStep primary q) = true
  · exact cosetHit_of_translated_ball hprimary (hball _ (hstep primary ▸ h1))
  by_cases hhit : ∃ c ∈ checks, rowMarked c.layer (denseStep c.shift q) = true
  · obtain ⟨c, hc, hmark⟩ := hhit
    obtain ⟨hentry, hlayer, hbudget⟩ := hvalid c hc
    have h := cosetHit_of_translated_ball hentry (hlayer _ (hstep c.shift ▸ hmark))
    exact ⟨h.1, solvedBy_mono h.2 hbudget⟩
  have hmiss : ∀ c ∈ checks, rowMarked c.layer (denseStep c.shift q) = false := by
    intro c hc
    cases h : rowMarked c.layer (denseStep c.shift q) with
    | false => rfl
    | true => exact (hhit ⟨c, hc, h⟩).elim
  have hp : PackedRowMember q (packedShiftResidual layer (missingRows layer) primary) := by
    rw [packedShiftResidual, fastRowPull_eq, packedRowMember_subtractRows, packedRowMember_missingRows]
    cases h : rowMarked layer q <;> cases h' : rowMarked layer (denseStep primary q) <;> simp_all
  obtain ⟨a, ha, hpoint⟩ := checkPointPatch_sound hcheck
    (packedRowMember_afterShifts checks _ pull hpull hp hmiss)
  have hinj : Function.Injective rowCoords := densePhaseTwo.injective.comp phaseCoordinates_bijective.1
  have hEq : a = g := inv_injective (hinj hpoint)
  exact hEq ▸ hpoints a ha

structure PointPatchedJob where
  job : PackedWindowJob
  points : List (List Turn)

def PointPatchedJob.check (certificate : PointPatchedJob) (window : PackedLayerWindow)
    (pull : preservedPhase → RowPull) (residual : preservedPhase → Array MissingRow) : Bool :=
  let job := certificate.job
  job.groups.length == window.layers.length &&
    job.base.length ≤ window.main.entryDepth && job.primary.length ≤ window.main.entryDepth &&
    match entryShift job.base job.primary with
    | none => false
    | some a =>
      let points := entryShiftsThrough job.base (window.main.entryDepth + window.main.radius)
        certificate.points
      checkPointPatch (subtractPackedShifts (job.probes window) (residual a) pull) points

theorem PointPatchedJob.check_sound {certificate : PointPatchedJob} {window : PackedLayerWindow}
    {budget : Nat} {pull : preservedPhase → RowPull} {residual : preservedPhase → Array MissingRow}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hresidual : ∀ a, residual a = packedShiftResidual window.main.bitmap
      (missingRows window.main.bitmap) a)
    (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : certificate.check window pull residual = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) : SolvedBy budget g := by
  simp only [PointPatchedJob.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨_, hbase⟩, hp⟩, hcheck⟩ := hcheck
  cases ha : entryShift certificate.job.base certificate.job.primary with
  | none => simp [ha] at hcheck
  | some a =>
    simp only [ha, hresidual] at hcheck
    rw [← hbudget]
    apply solvedBy_of_coset_coverage (wordPosition certificate.job.base) _ hg hphase
    have hb := (hwindow window.main (by simp [PackedLayerWindow.layers])).1
    have hprobes := certificate.job.probes_sound window hwindow
    rw [← hbudget] at hprobes
    exact checkPackedShiftsWithPoints_sound hpull (baseEntry_hit _ hbase) (entryShift_hit ha hp)
      hb hprobes (entryShiftsThrough_sound _ _ _) hcheck

def pointPatchedJobsCheck (jobs : List PointPatchedJob) (window : PackedLayerWindow) : Bool :=
  let primary := jobs.filterMap fun certificate => entryShift certificate.job.base certificate.job.primary
  let shifts := primary ++ jobs.flatMap fun certificate =>
    (certificate.job.probes window).map PackedShiftCheck.shift
  let pulls := TranslationMemo.build shifts (fun a => fastRowPull a⁻¹)
  let holes := missingRows window.main.bitmap
  let residuals := TranslationMemo.build primary (fun a => subtractRows window.main.bitmap (pulls.get a) holes)
  jobs.all fun certificate => certificate.check window pulls.get residuals.get

theorem pointPatchedJobsCheck_sound {jobs : List PointPatchedJob} {window : PackedLayerWindow}
    {budget : Nat} (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : pointPatchedJobsCheck jobs window = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ jobs) {g : PositionPerm}
    (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) :
    SolvedBy budget g := by
  unfold pointPatchedJobsCheck at hcheck
  apply PointPatchedJob.check_sound _ _ hbudget hwindow (List.all_eq_true.mp hcheck certificate hj) hg hphase
  · intro a
    rw [TranslationMemo.build_get, fastRowPull_eq]
  · intro a
    rw [TranslationMemo.build_get, TranslationMemo.build_get, packedShiftResidual]

end Rubik.Cube.Odd.HTM
