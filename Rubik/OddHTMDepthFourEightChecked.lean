module

public import Rubik.OddHTMDepthFourSevenChecked
public meta import Rubik.OddHTMDepthFourSevenChecked
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for further depth-four cosets. Each row gives a base,
a first alternate, and groups of entries for depths four through eight. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFourEightJobs : List PackedWindowJob :=
  ((include_str "OddHTMDepthFourEightJobs.txt").splitOn "\n").filterMap decodePackedWindowJob

def depthFourEightKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFourEightJobs.flatMap fun job => fastAxialOrbitKeys (jobKey job.base))

set_option maxRecDepth 8192 in
theorem depthFourEightCount_checked :
    depthFourEightJobs.length = 77 ∧ depthFourEightKeys.size = 1192 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFourEightJobs_checked :
    packedWindowJobsCheck depthFourEightJobs (phaseTwoEntryWindow 20 12 4) = true := by
  decide +native

theorem depthFourEight_job_solved (job : PackedWindowJob) (hj : job ∈ depthFourEightJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 12) (n := 4) (by decide)
  exact packedWindowJobsCheck_sound hwindow.2.1 hwindow.2.2 depthFourEightJobs_checked hj hg hphase

theorem depthFourEight_key_solved (w : List Turn)
    (h : depthFourEightKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFourEightKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFourEight_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
