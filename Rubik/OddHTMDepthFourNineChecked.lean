module

public import Rubik.OddHTMDepthFourEightChecked
public import Rubik.OddHTMCompactWindow
public import Rubik.OddHTMCompactOrbit
public meta import Rubik.OddHTMDepthFourEightChecked
public meta import Rubik.OddHTMCompactWindow
public meta import Rubik.OddHTMCompactOrbit
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for further depth-four cosets. Each row gives a base,
a first alternate, groups of entries for depths four through nine, and
solution words for any positions still uncovered by the translated layers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def depthFourNineJobs : List PackedWindowJob :=
  ((include_str "OddHTMDepthFourNineJobs.txt").splitOn "\n").filterMap decodePackedWindowJob

def depthFourNineKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFourNineJobs.flatMap fun job => compactOrbitKeys job.base)

def depthFourNineWindow : PackedLayerWindow :=
  let window := phaseTwoEntryWindow 20 11 5
  { window with lower := window.lower ++ [(phaseTwoEntryWindow 20 0 0).main] }

theorem depthFourNineWindow_spec :
    depthFourNineWindow.main.entryDepth + depthFourNineWindow.main.radius = 20 ∧
      ∀ layer ∈ depthFourNineWindow.layers, layer.valid 20 := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 11) (n := 5) (by decide)
  have hpoint := phaseTwoEntryWindow_spec (budget := 20) (start := 0) (n := 0) (by decide)
  refine ⟨hwindow.2.1, fun layer hl => ?_⟩
  change layer ∈ (phaseTwoEntryWindow 20 11 5).layers ++ [(phaseTwoEntryWindow 20 0 0).main] at hl
  rcases List.mem_append.mp hl with h | h
  · exact hwindow.2.2 layer h
  · exact hpoint.2.2 layer (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))

set_option maxRecDepth 8192 in
theorem depthFourNineCount_checked :
    depthFourNineJobs.length = 199 ∧ depthFourNineKeys.size = 3168 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFourNineJobs_checked :
    packedWindowJobsCheckCompact depthFourNineJobs depthFourNineWindow = true := by
  decide +native

theorem depthFourNine_job_solved (job : PackedWindowJob) (hj : job ∈ depthFourNineJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have hcheck := depthFourNineJobs_checked
  rw [packedWindowJobsCheckCompact_eq] at hcheck
  exact packedWindowJobsCheck_sound depthFourNineWindow_spec.1 depthFourNineWindow_spec.2 hcheck hj hg hphase

theorem depthFourNine_key_solved (w : List Turn)
    (h : depthFourNineKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFourNineKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  rw [compactOrbitKeys_eq] at ho
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFourNine_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
