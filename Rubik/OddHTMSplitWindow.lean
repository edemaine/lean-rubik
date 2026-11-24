module

public import Rubik.OddHTMFastPointWindow
import Mathlib.Tactic

/-! Check the larger phase-two layers first, then release them before building
the smaller layers. The intermediate state only stores the remaining rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace SplitWindow

def subtract (checks : List PackedShiftCheck) (rows : Array MissingRow) : Array MissingRow :=
  SharedPrefix.subtractAdaptive checks rows (fun a => fastRowPull a⁻¹)

private theorem subtract_eq (checks : List PackedShiftCheck) (rows : Array MissingRow) :
    subtract checks rows = subtractPackedShifts checks rows (fun a => rowPull a⁻¹) := by
  unfold subtract SharedPrefix.subtractAdaptive subtractPackedShifts
  apply congrArg (fun step => List.foldl step rows checks)
  funext prior c
  split
  · simp only [subtractRows, compactRowPull_subtract_eq]
  · simp only [fastRowPull_eq]

def lowerJob (job : PackedWindowJob) (n : Nat) : PackedWindowJob :=
  { job with groups := job.groups.drop n }

def prepareJob (upper : PackedLayerWindow) (holes : Array MissingRow)
    (certificate : PointPatchedJob) : Option (Array MissingRow) :=
  let j := certificate.job
  if j.base.length ≤ upper.main.entryDepth ∧ j.primary.length ≤ upper.main.entryDepth then
    (entryShift j.base j.primary).map fun a =>
      subtract (j.probes upper) (packedShiftResidual upper.main.bitmap holes a)
  else none

abbrev Prepared := Nat × List (PointPatchedJob × Option (Array MissingRow))

@[noinline] def prepare (certificates : List PointPatchedJob) (upper : PackedLayerWindow) :
    Prepared :=
  let holes := missingRows upper.main.bitmap
  (upper.layers.length, certificates.map fun c => (c, prepareJob upper holes c))

def finishJob (lower : PackedLayerWindow) (n budget : Nat)
    (certificate : PointPatchedJob) (remaining : Option (Array MissingRow)) : Bool :=
  certificate.job.groups.length == n + lower.layers.length &&
    match remaining with
    | none => false
    | some rows =>
      let final := subtract ((lowerJob certificate.job n).probes lower) rows
      FastPoints.checkPatch final certificate.job.base budget certificate.points

/-- The upper layers are built and consumed before evaluation builds the lower
layers. Passing builders permits the two sets of bitmaps to occupy the same memory. -/
def jobsCheck (certificates : List PointPatchedJob) (budget : Nat)
    (upper lower : Unit → PackedLayerWindow) : Bool :=
  let prepared := prepare certificates (upper ())
  let window := lower ()
  prepared.2.all fun (c, rows) => finishJob window prepared.1 budget c rows

theorem jobsCheck_sound {certificates : List PointPatchedJob} {budget : Nat}
    {upper lower : Unit → PackedLayerWindow}
    (hbudget : (upper ()).main.entryDepth + (upper ()).main.radius = budget)
    (hupper : ∀ layer ∈ (upper ()).layers, layer.valid budget)
    (hlower : ∀ layer ∈ (lower ()).layers, layer.valid budget)
    (hcheck : jobsCheck certificates budget upper lower = true)
    {certificate : PointPatchedJob} (hj : certificate ∈ certificates)
    {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action certificate.job.base)) :
    SolvedBy budget g := by
  let hi := upper ()
  let lo := lower ()
  let j := certificate.job
  let n := hi.layers.length
  let holes := missingRows hi.main.bitmap
  have hmem : (certificate, prepareJob hi holes certificate) ∈
      certificates.map (fun c => (c, prepareJob hi holes c)) :=
    List.mem_map.mpr ⟨certificate, hj, rfl⟩
  have hall : (certificates.map (fun c => (c, prepareJob hi holes c))).all
      (fun (c, rows) => finishJob lo n budget c rows) = true := hcheck
  have h := List.all_eq_true.mp hall _ hmem
  have hfinish := (Bool.and_eq_true_iff.mp h).2
  change (match prepareJob hi holes certificate with
    | none => false
    | some rows =>
      FastPoints.checkPatch (subtract ((lowerJob j n).probes lo) rows) j.base budget certificate.points)
    = true at hfinish
  by_cases hlen : j.base.length ≤ hi.main.entryDepth ∧ j.primary.length ≤ hi.main.entryDepth
  · cases ha : entryShift j.base j.primary with
    | none => simp [prepareJob, j, hlen, ha] at hfinish
    | some a =>
      have hready : prepareJob hi holes certificate =
          some (subtract (j.probes hi) (packedShiftResidual hi.main.bitmap holes a)) := by
        unfold prepareJob
        change (if j.base.length ≤ hi.main.entryDepth ∧ j.primary.length ≤ hi.main.entryDepth
          then (entryShift j.base j.primary).map _ else none) = _
        simp only [ite_eq_left hlen, ha, Option.map_some, j]
      rw [hready] at hfinish
      simp only [FastPoints.checkPatch_eq, subtract_eq] at hfinish
      have hprobes : ∀ p ∈ j.probes hi ++ (lowerJob j n).probes lo,
          p.sound (eval action j.base) budget := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact j.probes_sound hi hupper p hp
        · exact (lowerJob j n).probes_sound lo hlower p hp
      apply solvedBy_of_coset_coverage (wordPosition j.base) _ hg hphase
      have hball := (hupper hi.main (List.mem_cons_self)).1
      have hb : hi.main.entryDepth + hi.main.radius = budget := hbudget
      rw [← hb] at hprobes hfinish ⊢
      apply checkPackedShiftsWithPoints_sound (pull := fun a => rowPull a⁻¹)
        (checks := j.probes hi ++ (lowerJob j n).probes lo)
        (fun _ => rfl) (baseEntry_hit _ hlen.1) (entryShift_hit ha hlen.2)
        hball hprobes (entryShiftsThrough_sound _ _ _)
      simpa only [subtractPackedShifts, List.foldl_append] using hfinish
  · simp [prepareJob, j, hlen] at hfinish

end SplitWindow
end Rubik.Cube.Odd.HTM
