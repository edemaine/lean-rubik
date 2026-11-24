module

public import Rubik.OddHTMDepthFourNineChecked
public import Rubik.OddHTMBatchedWindow
public import Rubik.OddHTMCompactOrbit
public meta import Rubik.OddHTMDepthFourNineChecked
public meta import Rubik.OddHTMBatchedWindow
public meta import Rubik.OddHTMCompactOrbit
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for further depth-five cosets. Each row gives a base,
a first alternate, and groups of entries for depths five through nine. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFiveNineJobs : List PackedWindowJob :=
  ((include_str "OddHTMDepthFiveNineJobs.txt").splitOn "\n").filterMap decodePackedWindowJob

def depthFiveNineKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFiveNineJobs.flatMap fun job => compactOrbitKeys job.base)

set_option maxRecDepth 8192 in
theorem depthFiveNineCount_checked :
    depthFiveNineJobs.length = 1 ∧ depthFiveNineKeys.size = 16 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFiveNineJobs_checked :
    packedWindowJobsCheckBatched depthFiveNineJobs (phaseTwoEntryWindow 20 11 4) = true := by
  decide +native

theorem depthFiveNine_job_solved (job : PackedWindowJob) (hj : job ∈ depthFiveNineJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have hcheck := depthFiveNineJobs_checked
  rw [packedWindowJobsCheckBatched_eq] at hcheck
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 4) (by decide)
  exact packedWindowJobsCheck_sound hwindow.2.1 hwindow.2.2 hcheck hj hg hphase

theorem depthFiveNine_key_solved (w : List Turn)
    (h : depthFiveNineKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFiveNineKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFiveNine_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
