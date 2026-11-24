module

public import Rubik.OddHTMCornerRowCheck
import Mathlib.Tactic

/-! Share the phase-two bitmap scan across a batch of cosets. Each worker
keeps only the missing rows for its current corner permutation. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace RowBatchCheck

structure PreparedJob where
  primary : RowPull
  probes : List (ByteArray × RowPull)
  points : Std.HashSet DensePhaseTwo

def PreparedJob.check (j : PreparedJob) (layer : ByteArray) (rows : Array MissingRow) : Bool :=
  let first := subtractRows layer j.primary rows
  let rest := j.probes.foldl (fun prior (bitmap, pull) => subtractRows bitmap pull prior) first
  CornerRowCheck.checkPoints j.points rest

def prepare (certificate : PointPatchedJob) (window : PackedLayerWindow) : Option PreparedJob :=
  let j := certificate.job
  if j.groups.length == window.layers.length &&
      j.base.length ≤ window.main.entryDepth && j.primary.length ≤ window.main.entryDepth then
    (entryShift j.base j.primary).map fun primary =>
      let probes := j.probes window
      let pulls := TranslationMemo.build (primary :: probes.map PackedShiftCheck.shift)
        (fun a => fastRowPull a⁻¹)
      let points := Std.HashSet.ofList (FastPoints.pointCoords j.base
        (window.main.entryDepth + window.main.radius) certificate.points)
      ⟨pulls.get primary, probes.map (fun probe => (probe.layer, pulls.get probe.shift)), points⟩
  else none

def checkPrepared (layer : ByteArray) (jobs : List (Option PreparedJob)) : Bool :=
  CornerRowCheck.allCorners fun corner =>
    let rows := CornerRowCheck.missing layer corner
    jobs.all fun job => job.any (fun p => p.check layer rows)

/-- All certificates in the batch read the same missing rows. -/
def jobsCheck (certificates : List PointPatchedJob) (window : PackedLayerWindow) : Bool :=
  checkPrepared window.main.bitmap (certificates.map fun c => prepare c window)

private theorem allCorners_iff {check : Fin 40320 → Bool} :
    CornerRowCheck.allCorners check = true ↔ ∀ corner, check corner = true := by
  refine ⟨CornerRowCheck.allCorners_sound, fun h => ?_⟩
  simp only [CornerRowCheck.allCorners, Task.spawn, List.all_map, Function.comp_def, List.all_eq_true]
  exact fun i _ j _ => h (finProdFinEquiv (i, j))

private theorem checkPrepared_none (layer : ByteArray) : checkPrepared layer [none] = false := by
  cases h : checkPrepared layer [none] with
  | false => rfl
  | true =>
    have he := allCorners_iff.mp h 0
    simp at he

private theorem checkPrepared_single (c : PointPatchedJob) (window : PackedLayerWindow) :
    checkPrepared window.main.bitmap [prepare c window] = CornerRowCheck.checkJob c window := by
  cases hg : (c.job.groups.length == window.layers.length &&
      decide (c.job.base.length ≤ window.main.entryDepth) &&
      decide (c.job.primary.length ≤ window.main.entryDepth)) with
  | false =>
    simp only [prepare, hg, Bool.false_eq_true, ite_false, checkPrepared_none,
      CornerRowCheck.checkJob, Bool.false_and]
  | true =>
    cases hs : entryShift c.job.base c.job.primary with
    | none =>
      simp only [prepare, hg, ite_true, hs, Option.map_none, checkPrepared_none,
        CornerRowCheck.checkJob, Bool.true_and]
    | some a =>
      simp only [prepare, hg, ite_true, hs, Option.map_some, checkPrepared,
        List.all_cons, List.all_nil, Bool.and_true, Option.any_some, PreparedJob.check,
        CornerRowCheck.checkJob, Bool.true_and, CornerRowCheck.checks]

theorem jobsCheck_eq (certificates : List PointPatchedJob) (window : PackedLayerWindow) :
    jobsCheck certificates window = certificates.all (fun c => CornerRowCheck.checkJob c window) := by
  apply Bool.eq_iff_iff.mpr
  simp only [jobsCheck, ← checkPrepared_single, checkPrepared, allCorners_iff,
    List.all_map, Function.comp_def, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true]
  exact ⟨fun h c hc corner => h corner c hc, fun h corner c hc => h c hc corner⟩

theorem jobsCheck_sound {certificates : List PointPatchedJob} {window : PackedLayerWindow}
    {budget : Nat} (hbudget : window.main.entryDepth + window.main.radius = budget)
    (hwindow : ∀ layer ∈ window.layers, layer.valid budget)
    (hcheck : jobsCheck certificates window = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ certificates)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) : SolvedBy budget g := by
  rw [jobsCheck_eq] at hcheck
  exact CornerRowCheck.checkJob_sound hbudget hwindow (List.all_eq_true.mp hcheck _ hj) hg hphase

end RowBatchCheck
end Rubik.Cube.Odd.HTM
