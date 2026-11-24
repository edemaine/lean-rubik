module

public import Rubik.OddHTMDepthFiveTenChecked
public import Rubik.OddHTMFastPointWindow
public meta import Rubik.OddHTMDepthFiveTenChecked
public meta import Rubik.OddHTMFastPointWindow
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for deferred depth-five cosets using entries through ten turns
and individual solutions for the remaining positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFiveTenFollowupLines : List (List String) :=
  ((include_str "OddHTMDepthFiveTenFollowupJobs.txt").splitOn "\n\n").map fun block => block.splitOn "\n"

def depthFiveTenFollowupBatches : List (List PointPatchedJob) :=
  depthFiveTenFollowupLines.map (List.filterMap decodeDepthFiveTenJob)

def depthFiveTenFollowupRepresentatives : List (List Turn) :=
  depthFiveTenFollowupLines.flatten.filterMap fun line =>
    if line.isEmpty then none else decodePackedWord (line.take 5).toString

def depthFiveTenFollowupKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveTenFollowupRepresentatives.flatMap compactOrbitKeys)

set_option maxRecDepth 8192 in
theorem depthFiveTenFollowupCount_checked :
    depthFiveTenFollowupBatches.length = 37 ∧ depthFiveTenFollowupBatches.flatten.length = 66 ∧
      depthFiveTenFollowupKeys.size = 1040 ∧
      (depthFiveTenFollowupBatches.flatten.map fun job => job.points.length).sum = 1410386 ∧
      (depthFiveTenFollowupBatches.flatten.map fun job => job.job.base) = depthFiveTenFollowupRepresentatives := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveTenFollowupJobs_checked :
    FastPoints.jobsCheck depthFiveTenFollowupBatches (phaseTwoEntryWindow 20 10 5) 2 = true := by
  decide +native

theorem depthFiveTenFollowup_job_solved (job : PointPatchedJob) (hj : job ∈ depthFiveTenFollowupBatches.flatten)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 10) (n := 5) (by decide)
  have h := depthFiveTenFollowupJobs_checked
  rw [FastPoints.jobsCheck_eq] at h
  exact SharedPrefix.jobsCheck_sound hwindow.2.1 hwindow.2.2 h hj hg hphase

theorem depthFiveTenFollowup_key_solved (w : List Turn)
    (h : depthFiveTenFollowupKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveTenFollowupKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨base, hb, ho⟩ := List.mem_flatMap.mp h
  rw [← depthFiveTenFollowupCount_checked.2.2.2.2] at hb
  obtain ⟨job, hj, rfl⟩ := List.mem_map.mp hb
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthFiveTenFollowup_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
