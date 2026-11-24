module

public import Rubik.OddHTMCornerRowCheck
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Process a corner and edge pair directly. The check stops consulting
translated layers once that row is covered. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace RowMaskCheck

open CosetBitmap

def after : List (ByteArray × RowPull) → MissingRow → UInt16
  | [], row => row.mask
  | (layer, pull) :: rest, row =>
      if row.mask == 0 then 0 else after rest (subtractRow layer pull row)

theorem after_bit (shifts : List (ByteArray × preservedPhase)) (pull : preservedPhase → RowPull)
    (hpull : ∀ a, pull a = rowPull a⁻¹) (row : MissingRow) (m : Fin 12) :
    (after (shifts.map fun (layer,a) => (layer, pull a)) row).toNat.testBit m.val =
      (row.mask.toNat.testBit m.val &&
        shifts.all fun (layer,a) => !rowMarked layer (denseStep a (row.corner, row.edge, m))) := by
  induction shifts generalizing row with
  | nil => simp [after]
  | cons item rest ih =>
    obtain ⟨layer, a⟩ := item
    by_cases h : row.mask = 0
    · simp [after, h]
    · have hb : (row.mask == 0) = false := beq_eq_false_iff_ne.mpr h
      simp only [List.map_cons, after, hb, Bool.false_eq_true, ↓reduceIte, List.all_cons]
      rw [ih, hpull, subtractRow_bit]
      simp only [subtractRow, Bool.and_assoc]

def checks (layer : ByteArray) (primary : preservedPhase) (probes : List PackedShiftCheck)
    (pull : preservedPhase → RowPull) (points : Std.HashSet DensePhaseTwo) : Bool :=
  let shifts := (layer, primary) :: probes.map (fun c => (c.layer, c.shift))
  let translated := shifts.map (fun (bitmap, a) => (bitmap, pull a))
  let edges := List.finRange 40320
  CornerRowCheck.allCorners fun corner =>
    edges.all fun edge =>
      let bits := after translated ⟨corner, edge, missingRowMask layer corner edge⟩
      bits == 0 || (List.finRange 12).all fun m =>
        !bits.toNat.testBit m.val || points.contains (corner, edge, m)

theorem checks_sound {layer : ByteArray} {primary : preservedPhase} {probes : List PackedShiftCheck}
    {pull : preservedPhase → RowPull} {points : List preservedPhase}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (h : checks layer primary probes pull (Std.HashSet.ofList (points.map fun a => rowCoords a⁻¹)) = true) :
    checkPointPatch (subtractPackedShifts probes (packedShiftResidual layer (missingRows layer) primary)
      pull) points = true := by
  apply CornerRowCheck.checkPointPatch_of_members
  intro q hq
  obtain ⟨hprimary, hprobes⟩ := (CornerRowCheck.member_after_shifts probes _ pull hpull).mp hq
  rw [packedShiftResidual, fastRowPull_eq, packedRowMember_subtractRows, packedRowMember_missingRows]
    at hprimary
  let shifts := (layer, primary) :: probes.map (fun c => (c.layer, c.shift))
  let row : MissingRow := ⟨q.1, q.2.1, missingRowMask layer q.1 q.2.1⟩
  let bits := after (shifts.map fun (bitmap, a) => (bitmap, pull a)) row
  have hbits : bits.toNat.testBit q.2.2.val = true := by
    dsimp only [bits]
    rw [after_bit _ _ hpull]
    simp only [row, shifts, missingRowMask_bit, Prod.eta, hprimary.1, Bool.not_false,
      Bool.true_and, List.all_cons, hprimary.2, List.all_map, Function.comp_def]
    exact List.all_eq_true.mpr fun c hc => by simp only [hprobes c hc, Bool.not_false]
  have hnz : (bits == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro hzero
    simp [hzero] at hbits
  unfold checks at h
  have hcorner := CornerRowCheck.allCorners_sound h q.1
  have hedge := List.all_eq_true.mp hcorner q.2.1 (List.mem_finRange q.2.1)
  change (bits == 0 || (List.finRange 12).all fun m =>
    !bits.toNat.testBit m.val || (Std.HashSet.ofList (points.map fun a => rowCoords a⁻¹)).contains
      (q.1, q.2.1, m)) = true at hedge
  simp only [hnz, Bool.false_or] at hedge
  have found := List.all_eq_true.mp hedge q.2.2 (List.mem_finRange q.2.2)
  simp only [hbits, Bool.not_true, Bool.false_or, Prod.eta, Std.HashSet.contains_ofList,
    List.contains_iff_mem] at found
  exact List.mem_map.mp found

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

end RowMaskCheck
end Rubik.Cube.Odd.HTM
