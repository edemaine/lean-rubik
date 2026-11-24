module

public import Rubik.OddHTMCornerRowCheck
public import Rubik.OddHTMCompactOrbit
public import Rubik.OddHTMDepthFourSevenChecked
public meta import Rubik.OddHTMCornerRowCheck
public meta import Rubik.OddHTMCompactOrbit
public meta import Rubik.OddHTMDepthFourSevenChecked
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Six-turn phase-one cosets covered by entries through seven turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthSixSevenJobs : List PointPatchedJob :=
  ((include_str "OddHTMDepthSixSevenJobs.txt").splitOn "\n").filterMap fun line =>
    (decodePackedWindowJob line).map fun job => ⟨job, []⟩

def depthSixSevenKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthSixSevenJobs.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthSixSevenCount_checked : depthSixSevenJobs.length = 4 ∧ depthSixSevenKeys.size = 25 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthSixSevenJobs_checked :
    (depthSixSevenJobs.all fun job => CornerRowCheck.checkJob job (phaseTwoEntryWindow 20 13 1)) = true := by
  change (let window := phaseTwoEntryWindow 20 13 1
          depthSixSevenJobs.all fun job => CornerRowCheck.checkJob job window) = true
  decide +native

theorem depthSixSeven_job_solved (job : PointPatchedJob) (hj : job ∈ depthSixSevenJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 13) (n := 1) (by decide)
  exact CornerRowCheck.checkJob_sound hwindow.2.1 hwindow.2.2
    (List.all_eq_true.mp depthSixSevenJobs_checked job hj) hg hphase

theorem depthSixSeven_key_solved (w : List Turn)
    (h : depthSixSevenKeys.contains (jobIndex (jobKey w)) = true) : SolvedBy 20 (eval action w) := by
  rw [depthSixSevenKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp => depthSixSeven_job_solved job hj hg hp

end Rubik.Cube.Odd.HTM
