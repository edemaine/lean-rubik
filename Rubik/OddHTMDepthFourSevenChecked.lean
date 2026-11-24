module

public import Rubik.OddHTMPackedWindow
public import Rubik.OddHTMFastAxial
public meta import Rubik.OddHTMPackedWindow
public meta import Rubik.OddHTMPackedJob
public meta import Rubik.OddHTMFastAxial
public meta import Rubik.OddHTMFastRowPull
public meta import Rubik.OddHTMTranslationMemo
public meta import Rubik.OddHTMRowMissing
public meta import Rubik.OddHTMRowParallel
public meta import Rubik.OddHTMRowBitmap
public meta import RubikKernel.RowBitmap
public meta import RubikKernel.RowMissing
public meta import RubikKernel.RowParallel
public meta import RubikKernel.VectorRank
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Certificates for further depth-four cosets. Each row gives a base,
a first alternate, and groups of entries for depths four through seven. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def decodePackedWindowJob (line : String) : Option PackedWindowJob := do
  let first :: lower := line.splitOn "|" | none
  let base :: primary :: early ← decodePackedWords first | none
  let later ← lower.mapM decodePackedWords
  return ⟨base, primary, early :: later⟩

def depthFourSevenJobs : List PackedWindowJob :=
  ((include_str "OddHTMDepthFourSevenJobs.txt").splitOn "\n").filterMap decodePackedWindowJob

def depthFourSevenKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFourSevenJobs.flatMap fun job => fastAxialOrbitKeys (jobKey job.base))

set_option maxRecDepth 8192 in
theorem depthFourSevenCount_checked :
    depthFourSevenJobs.length = 40 ∧ depthFourSevenKeys.size = 584 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFourSevenJobs_checked :
    packedWindowJobsCheck depthFourSevenJobs (phaseTwoEntryWindow 20 13 3) = true := by
  decide +native

theorem depthFourSeven_job_solved (job : PackedWindowJob) (hj : job ∈ depthFourSevenJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 13) (n := 3) (by decide)
  exact packedWindowJobsCheck_sound hwindow.2.1 hwindow.2.2 depthFourSevenJobs_checked hj hg hphase

theorem depthFourSeven_key_solved (w : List Turn)
    (h : depthFourSevenKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFourSevenKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFourSeven_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
