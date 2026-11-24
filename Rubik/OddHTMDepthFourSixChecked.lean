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
a first alternate, and groups of entries for depths four, five, and six. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def decodeSixEntryJob (line : String) : Option PackedWindowJob := do
  let [upper, mid, lower] := line.splitOn "|" | none
  let base :: primary :: early ← decodePackedWords upper | none
  let late ← decodePackedWords mid
  let extra ← decodePackedWords lower
  return ⟨base, primary, [early, late, extra]⟩

def depthFourSixJobs : List PackedWindowJob :=
  ((include_str "OddHTMDepthFourSixJobs.txt").splitOn "\n").filterMap decodeSixEntryJob

def depthFourSixKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFourSixJobs.flatMap fun job => fastAxialOrbitKeys (jobKey job.base))

set_option maxRecDepth 8192 in
theorem depthFourSixCount_checked :
    depthFourSixJobs.length = 57 ∧ depthFourSixKeys.size = 896 := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFourSixJobs_checked :
    packedWindowJobsCheck depthFourSixJobs (phaseTwoEntryWindow 20 14 2) = true := by
  decide +native

theorem depthFourSix_job_solved (job : PackedWindowJob) (hj : job ∈ depthFourSixJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have hwindow := phaseTwoEntryWindow_spec (budget := 20) (start := 14) (n := 2) (by decide)
  exact packedWindowJobsCheck_sound hwindow.2.1 hwindow.2.2 depthFourSixJobs_checked hj hg hphase

theorem depthFourSix_key_solved (w : List Turn)
    (h : depthFourSixKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFourSixKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  exact solvedBy_of_fastAxialOrbitKeys ho fun g hg hp =>
    depthFourSix_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
