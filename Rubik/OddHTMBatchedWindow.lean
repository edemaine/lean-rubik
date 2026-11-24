module

public import Rubik.OddHTMPackedWindow
import Mathlib.Tactic

/-! Discard a row as soon as the translated layers cover it. This shares
rank tables across rows and shrinks the input to each subsequent pass. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

private def step (r : MissingRow) (check : ByteArray × RowPull) : MissingRow :=
  if r.mask == 0 then r else subtractRow check.1 check.2 r

private theorem foldl_step_of_zero (checks : List (ByteArray × RowPull)) (r : MissingRow)
    (h : r.mask = 0) : (checks.foldl step r).mask == 0 := by
  induction checks with
  | nil => simp [h]
  | cons check rest ih => simpa [step, h] using ih

private theorem residualRowsCovered_cons (layer : ByteArray) (pull : RowPull)
    (checks : List (ByteArray × RowPull)) (rows : Array MissingRow) :
    residualRowsCovered ((layer, pull) :: checks) rows =
      residualRowsCovered checks (subtractRows layer pull rows) := by
  apply Bool.eq_iff_iff.mpr
  change ((rows.all fun r => (checks.foldl step (step r (layer, pull))).mask == 0) = true) ↔
    ((subtractRows layer pull rows).all fun r => (checks.foldl step r).mask == 0) = true
  simp only [Array.all_eq_true_iff_forall_mem]
  constructor
  · intro h s hs
    obtain ⟨r, hr, he⟩ := Array.mem_filterMap.mp hs
    change (if (subtractRow layer pull r).mask == 0 then none else some (subtractRow layer pull r)) =
      some s at he
    split at he
    · contradiction
    · rename_i hnonzero
      obtain rfl := Option.some.inj he
      have hrn : (r.mask == 0) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro hz
        apply hnonzero
        simp [subtractRow, hz]
      simpa only [step, Prod.fst, Prod.snd, hrn, Bool.false_eq_true, ↓reduceIte] using h r hr
  · intro h r hr
    by_cases hz : r.mask = 0
    · simpa [step, hz] using foldl_step_of_zero checks r hz
    have hn := beq_eq_false_iff_ne.mpr hz
    simp only [step, hn, Bool.false_eq_true, ↓reduceIte]
    let s := subtractRow layer pull r
    by_cases hs : s.mask = 0
    · exact foldl_step_of_zero checks s hs
    have hmem : s ∈ subtractRows layer pull rows := by
      apply Array.mem_filterMap.mpr
      refine ⟨r, hr, ?_⟩
      change (if s.mask == 0 then none else some s) = some s
      simp [hs]
    exact h s hmem

def residualRowsCoveredByPasses (checks : List (ByteArray × RowPull))
    (rows : Array MissingRow) : Bool :=
  (checks.foldl (fun prior (layer, pull) => subtractRows layer pull prior) rows).all (fun r => r.mask == 0)

theorem residualRowsCoveredByPasses_eq (checks : List (ByteArray × RowPull)) (rows : Array MissingRow) :
    residualRowsCoveredByPasses checks rows = residualRowsCovered checks rows := by
  induction checks generalizing rows with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨layer, pull⟩ := head
    rw [residualRowsCovered_cons, ← ih]
    rfl

end Rubik.Cube.Odd.HTM.CosetBitmap

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def packedWindowJobsCheckBatched (jobs : List PackedWindowJob) (window : PackedLayerWindow) : Bool :=
  let primary := jobs.filterMap fun job => entryShift job.base job.primary
  let shifts := primary ++ jobs.flatMap fun job => (job.probes window).map PackedShiftCheck.shift
  let pulls := TranslationMemo.build shifts (fun a => fastRowPull a⁻¹)
  let holes := missingRows window.main.bitmap
  let residuals := TranslationMemo.build primary (fun a => subtractRows window.main.bitmap (pulls.get a) holes)
  jobs.all fun job =>
    job.groups.length == window.layers.length &&
    job.base.length ≤ window.main.entryDepth && job.primary.length ≤ window.main.entryDepth &&
    match entryShift job.base job.primary with
    | none => false
    | some a => residualRowsCoveredByPasses
      ((job.probes window).map fun check => (check.layer, pulls.get check.shift)) (residuals.get a)

theorem packedWindowJobsCheckBatched_eq (jobs : List PackedWindowJob) (window : PackedLayerWindow) :
    packedWindowJobsCheckBatched jobs window = packedWindowJobsCheck jobs window := by
  simp only [packedWindowJobsCheckBatched, packedWindowJobsCheck, PackedWindowJob.check,
    residualRowsCoveredByPasses_eq, checkPackedShifts]
  rfl

end Rubik.Cube.Odd.HTM
