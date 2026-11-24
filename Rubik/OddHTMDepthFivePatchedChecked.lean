module

public import Rubik.OddHTMDepthFourNineChecked
public import Rubik.OddHTMPointWindow
public import Rubik.OddHTMCompactOrbit
public meta import Rubik.OddHTMDepthFourNineChecked
public meta import Rubik.OddHTMPointWindow
public meta import Rubik.OddHTMCompactOrbit
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for further depth-five cosets. Each row gives a base,
a first alternate, groups of entries for depths five through nine, and
individual words for the final uncovered positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def decodePointPatchedJob (line : String) : Option PointPatchedJob := do
  let groups := line.trimAscii.toString.splitOn "|"
  let last ← groups.getLast?
  let job ← decodePackedWindowJob (String.intercalate "|" groups.dropLast)
  let points ← decodePackedWords last
  return ⟨job, points⟩

def depthFivePatchedJobs : List PointPatchedJob :=
  ((include_str "OddHTMDepthFivePatchedJobs.txt").splitOn "
").filterMap decodePointPatchedJob

def depthFivePatchedKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFivePatchedJobs.flatMap fun job => compactOrbitKeys job.job.base)

set_option maxRecDepth 8192 in
theorem depthFivePatchedCount_checked :
    depthFivePatchedJobs.length = 1 ∧ depthFivePatchedKeys.size = 16 ∧
      (depthFivePatchedJobs.map fun job => job.points.length).sum = 4920 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFivePatchedJobs_checked :
    pointPatchedJobsCheck depthFivePatchedJobs (phaseTwoEntryWindow 20 11 4) = true := by
  decide +native

theorem depthFivePatched_job_solved (job : PointPatchedJob) (hj : job ∈ depthFivePatchedJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 4) (by decide)
  exact pointPatchedJobsCheck_sound hwindow.2.1 hwindow.2.2 depthFivePatchedJobs_checked hj hg hphase

theorem depthFivePatched_key_solved (w : List Turn)
    (h : depthFivePatchedKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFivePatchedKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFivePatched_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
