module

public import Rubik.OddHTMFastPointWindow
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Check deeper phase-one entries without materializing the missing rows
of the full phase-two ball. Each corner permutation is checked separately. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace CornerRowCheck

def missing (bytes : ByteArray) (corner : Fin 40320) : Array MissingRow :=
  collectMissingEdges bytes corner 40320 le_rfl #[]

theorem member_missing {bytes : ByteArray} {corner : Fin 40320} {q : DensePhaseTwo} :
    PackedRowMember q (missing bytes corner) ↔ q.1 = corner ∧ rowMarked bytes q = false := by
  constructor
  · rintro ⟨r, hr, hc, he, hm⟩
    rcases (mem_collectMissingEdges _ _ _ _ _ _).mp hr with hnil | ⟨hcorner, _, hmask, _⟩
    · simp at hnil
    · refine ⟨hc.symm.trans hcorner, ?_⟩
      rw [hmask, ← hcorner, hc, he, missingRowMask_bit, Prod.eta] at hm
      cases hb : rowMarked bytes q with
      | false => rfl
      | true => simp [hb] at hm
  · rintro ⟨hc, hm⟩
    obtain ⟨r, hr, hcorner, he, hbit⟩ := (packedRowMember_missingRows bytes q).mpr hm
    have hrow := (mem_missingRows bytes r).mp hr
    have hc' := hcorner.trans hc
    refine ⟨r, (mem_collectMissingEdges _ _ _ _ _ _).mpr
      (Or.inr ⟨hc', r.edge.isLt, hc' ▸ hrow.1, hrow.2⟩), hcorner, he, hbit⟩

theorem member_after_shifts {q : DensePhaseTwo} (checks : List PackedShiftCheck)
    (rows : Array MissingRow) (pull : preservedPhase → RowPull)
    (hpull : ∀ a, pull a = rowPull a⁻¹) :
    PackedRowMember q (subtractPackedShifts checks rows pull) ↔
      PackedRowMember q rows ∧ ∀ c ∈ checks, rowMarked c.layer (denseStep c.shift q) = false := by
  induction checks generalizing rows with
  | nil => simp [subtractPackedShifts]
  | cons c rest ih =>
    change PackedRowMember q (subtractPackedShifts rest (subtractRows c.layer (pull c.shift) rows) pull) ↔ _
    rw [ih, hpull, packedRowMember_subtractRows, List.forall_mem_cons, and_assoc]

def checkPoints (points : Std.HashSet DensePhaseTwo) (rows : Array MissingRow) : Bool :=
  rows.all fun r => (List.finRange 12).all fun m =>
    !r.mask.toNat.testBit m.val || points.contains (r.corner, r.edge, m)

theorem checkPointPatch_of_members {rows : Array MissingRow} {points : List preservedPhase}
    (h : ∀ q, PackedRowMember q rows → ∃ a ∈ points, rowCoords a⁻¹ = q) :
    checkPointPatch rows points = true := by
  unfold checkPointPatch
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro m _
  cases hm : r.mask.toNat.testBit m.val with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
    exact List.mem_map.mpr (h (r.corner, r.edge, m) ⟨r, hr, rfl, rfl, hm⟩)

def allCorners (check : Fin 40320 → Bool) : Bool :=
  ((List.finRange 24).map fun outer => Task.spawn fun () =>
    (List.finRange 1680).all fun inner => check (finProdFinEquiv (outer, inner))).all Task.get

theorem allCorners_sound {check : Fin 40320 → Bool} (h : allCorners check = true)
    (corner : Fin 40320) : check corner = true := by
  have h' : ((List.finRange 24).all fun outer =>
      (List.finRange 1680).all fun inner => check (finProdFinEquiv (outer, inner))) = true := by
    simpa [allCorners, Task.spawn, Function.comp_def] using h
  let pair := (finProdFinEquiv (m := 24) (n := 1680)).symm corner
  have found := List.all_eq_true.mp (List.all_eq_true.mp h' pair.1 (List.mem_finRange pair.1))
    pair.2 (List.mem_finRange pair.2)
  simpa only [Prod.eta, pair, Equiv.apply_symm_apply] using found

def checks (layer : ByteArray) (primary : preservedPhase) (probes : List PackedShiftCheck)
    (pull : preservedPhase → RowPull) (points : Std.HashSet DensePhaseTwo) : Bool :=
  let primaryPull := pull primary
  let layers := probes.map fun probe => (probe.layer, pull probe.shift)
  allCorners fun corner =>
    let rows := subtractRows layer primaryPull (missing layer corner)
    let residual := layers.foldl (fun prior check => subtractRows check.1 check.2 prior) rows
    checkPoints points residual

theorem checks_sound {layer : ByteArray} {primary : preservedPhase} {probes : List PackedShiftCheck}
    {pull : preservedPhase → RowPull} {points : List preservedPhase}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (h : checks layer primary probes pull (Std.HashSet.ofList (points.map fun a => rowCoords a⁻¹)) = true) :
    checkPointPatch (subtractPackedShifts probes (packedShiftResidual layer (missingRows layer) primary)
      pull) points = true := by
  apply checkPointPatch_of_members
  intro q hq
  obtain ⟨hprimary, hprobes⟩ := (member_after_shifts probes _ pull hpull).mp hq
  rw [packedShiftResidual, fastRowPull_eq, packedRowMember_subtractRows, packedRowMember_missingRows]
    at hprimary
  unfold checks at h
  have hchecked := allCorners_sound h q.1
  simp only [List.foldl_map] at hchecked
  change checkPointPatch
    (subtractPackedShifts probes (subtractRows layer (pull primary) (missing layer q.1)) pull)
    points = true at hchecked
  apply checkPointPatch_sound hchecked
  apply (member_after_shifts probes _ pull hpull).mpr
  refine ⟨?_, hprobes⟩
  rw [hpull, packedRowMember_subtractRows, member_missing]
  exact ⟨⟨rfl, hprimary.1⟩, hprimary.2⟩

def checkJob (certificate : PointPatchedJob) (window : PackedLayerWindow) : Bool :=
  let j := certificate.job
  j.groups.length == window.layers.length &&
    j.base.length ≤ window.main.entryDepth && j.primary.length ≤ window.main.entryDepth &&
    match entryShift j.base j.primary with
    | none => false
    | some primary =>
      let probes := j.probes window
      let pulls := TranslationMemo.build (primary :: probes.map PackedShiftCheck.shift)
        (fun a => fastRowPull a⁻¹)
      let points := Std.HashSet.ofList (FastPoints.pointCoords j.base
        (window.main.entryDepth + window.main.radius) certificate.points)
      checks window.main.bitmap primary probes pulls.get points

theorem checkJob_sound {certificate : PointPatchedJob} {window : PackedLayerWindow} {budget : Nat}
    (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : checkJob certificate window = true) {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) : SolvedBy budget g := by
  apply PointPatchedJob.check_sound (pull := fun a => rowPull a⁻¹)
    (residual := fun a => packedShiftResidual window.main.bitmap (missingRows window.main.bitmap) a)
    (fun _ => rfl) (fun _ => rfl) hbudget hwindow ?_ hg hphase
  simp only [checkJob, PointPatchedJob.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck ⊢
  refine ⟨hcheck.1, ?_⟩
  cases h : entryShift certificate.job.base certificate.job.primary with
  | none => simp [h] at hcheck
  | some primary =>
    simp only [h, FastPoints.pointCoords_eq] at hcheck ⊢
    let probes := certificate.job.probes window
    let pulls := TranslationMemo.build (primary :: probes.map PackedShiftCheck.shift)
      (fun a => fastRowPull a⁻¹)
    have hpull (a : preservedPhase) : pulls.get a = rowPull a⁻¹ := by
      rw [TranslationMemo.build_get, fastRowPull_eq]
    have he := checks_sound (pull := pulls.get) hpull hcheck.2
    rw [funext hpull] at he
    exact he

end CornerRowCheck
end Rubik.Cube.Odd.HTM
