module

public import Rubik.OddHTMDepthFivePatchedChecked
public import Rubik.OddHTMSharedPrefix
public meta import Rubik.OddHTMDepthFivePatchedChecked
public meta import Rubik.OddHTMSharedPrefix
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Further depth-five certificates with individual solutions for residual positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFiveExtendedBatches : List (List PointPatchedJob) :=
  ((include_str "OddHTMDepthFiveExtendedJobs.txt").splitOn "\n\n").map fun block =>
    (block.splitOn "\n").filterMap decodePointPatchedJob

def depthFiveExtendedKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveExtendedBatches.flatten.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthFiveExtendedCount_checked :
    depthFiveExtendedBatches.length = 113 ∧ depthFiveExtendedBatches.flatten.length = 175 ∧
      depthFiveExtendedKeys.size = 2760 ∧
      (depthFiveExtendedBatches.flatten.map fun job => job.points.length).sum = 314785 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveExtendedJobs_checked :
    SharedPrefix.jobsCheck depthFiveExtendedBatches (phaseTwoEntryWindow 20 11 4) 2 = true := by
  decide +native

theorem depthFiveExtended_job_solved (job : PointPatchedJob) (hj : job ∈ depthFiveExtendedBatches.flatten)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 4) (by decide)
  exact SharedPrefix.jobsCheck_sound hwindow.2.1 hwindow.2.2 depthFiveExtendedJobs_checked hj hg hphase

theorem depthFiveExtended_key_solved (w : List Turn)
    (h : depthFiveExtendedKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveExtendedKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthFiveExtended_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
