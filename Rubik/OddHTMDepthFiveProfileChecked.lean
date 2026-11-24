module

public import Rubik.OddHTMDepthFivePatchedChecked
public import Rubik.OddHTMSharedPrefix
public meta import Rubik.OddHTMDepthFivePatchedChecked
public meta import Rubik.OddHTMSharedPrefix
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! More depth-five certificates, grouped by their opening translations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFiveProfileBatches : List (List PointPatchedJob) :=
  ((include_str "OddHTMDepthFiveProfileJobs.txt").splitOn "\n\n").map fun block =>
    (block.splitOn "\n").filterMap decodePointPatchedJob

def depthFiveProfileKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveProfileBatches.flatten.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthFiveProfileCount_checked :
    depthFiveProfileBatches.flatten.length = 160 ∧ depthFiveProfileKeys.size = 2284 ∧
      (depthFiveProfileBatches.flatten.map fun job => job.points.length).sum = 31478 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveProfileJobs_checked :
    SharedPrefix.jobsCheck depthFiveProfileBatches (phaseTwoEntryWindow 20 11 4) 2 = true := by
  decide +native

theorem depthFiveProfile_job_solved (job : PointPatchedJob) (hj : job ∈ depthFiveProfileBatches.flatten)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 4) (by decide)
  exact SharedPrefix.jobsCheck_sound hwindow.2.1 hwindow.2.2 depthFiveProfileJobs_checked hj hg hphase

theorem depthFiveProfile_key_solved (w : List Turn)
    (h : depthFiveProfileKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveProfileKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthFiveProfile_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
