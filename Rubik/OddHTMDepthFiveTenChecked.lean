module

public import Rubik.OddHTMDepthFivePatchedChecked
public import Rubik.OddHTMFastPointWindow
public meta import Rubik.OddHTMDepthFivePatchedChecked
public meta import Rubik.OddHTMFastPointWindow
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Depth-five certificates using entries through ten turns and individual
solutions for the remaining positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def decodeDepthFiveTenJob (line : String) : Option PointPatchedJob := do
  let groups := line.trimAscii.toString.splitOn "|"
  let last ← groups.getLast?
  let job ← decodePackedWindowJob (String.intercalate "|" groups.dropLast)
  let reversed ← (last.splitOn " ").foldlM (fun acc packed => do
    if packed.isEmpty then pure acc else pure ((← decodePackedWord packed) :: acc))
    ([] : List (List Turn))
  pure ⟨job, reversed.reverse⟩

def depthFiveTenBatches : List (List PointPatchedJob) :=
  ((include_str "OddHTMDepthFiveTenJobs.txt").splitOn "\n\n").map fun block =>
    (block.splitOn "\n").filterMap decodeDepthFiveTenJob

def depthFiveTenKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveTenBatches.flatten.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthFiveTenCount_checked :
    depthFiveTenBatches.length = 13 ∧ depthFiveTenBatches.flatten.length = 17 ∧
      depthFiveTenKeys.size = 264 ∧
      (depthFiveTenBatches.flatten.map fun job => job.points.length).sum = 584540 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveTenJobs_checked :
    FastPoints.jobsCheck depthFiveTenBatches (phaseTwoEntryWindow 20 10 5) 2 = true := by
  decide +native

theorem depthFiveTen_job_solved (job : PointPatchedJob) (hj : job ∈ depthFiveTenBatches.flatten)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 10) (n := 5) (by decide)
  have h := depthFiveTenJobs_checked
  rw [FastPoints.jobsCheck_eq] at h
  exact SharedPrefix.jobsCheck_sound hwindow.2.1 hwindow.2.2 h hj hg hphase

theorem depthFiveTen_key_solved (w : List Turn)
    (h : depthFiveTenKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveTenKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthFiveTen_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
