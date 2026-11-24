module

public import Rubik.OddHTMDepthFiveTenChecked
public import Rubik.OddHTMFastPointWindow
public meta import Rubik.OddHTMDepthFiveTenChecked
public meta import Rubik.OddHTMFastPointWindow
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Further selected depth-five certificates using entries through nine turns
and individual solutions for the remaining positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFiveFollowupBatches : List (List PointPatchedJob) :=
  ((include_str "OddHTMDepthFiveFollowupJobs.txt").splitOn "\n\n").map fun block =>
    (block.splitOn "\n").filterMap decodeDepthFiveTenJob

def depthFiveFollowupKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveFollowupBatches.flatten.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthFiveFollowupCount_checked :
    depthFiveFollowupBatches.length = 136 ∧ depthFiveFollowupBatches.flatten.length = 163 ∧
      depthFiveFollowupKeys.size = 2608 ∧
      (depthFiveFollowupBatches.flatten.map fun job => job.points.length).sum = 431957 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveFollowupJobs_checked :
    FastPoints.jobsCheck depthFiveFollowupBatches (phaseTwoEntryWindow 20 11 4) 2 = true := by
  decide +native

theorem depthFiveFollowup_job_solved (job : PointPatchedJob) (hj : job ∈ depthFiveFollowupBatches.flatten)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 4) (by decide)
  have h := depthFiveFollowupJobs_checked
  rw [FastPoints.jobsCheck_eq] at h
  exact SharedPrefix.jobsCheck_sound hwindow.2.1 hwindow.2.2 h hj hg hphase

theorem depthFiveFollowup_key_solved (w : List Turn)
    (h : depthFiveFollowupKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveFollowupKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthFiveFollowup_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
