module

public import Rubik.OddHTMPackedJob
public import Rubik.OddHTMAxialSolves
public meta import Rubik.OddHTMJobCover
public meta import Rubik.OddHTMPackedJob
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

/-! Word certificates for representatives of the axial orbits of
depth-four cosets covered by the sixteen-move and fifteen-move phase-two layers. Characters A through R index `turns`.
The initial words in each row are the base and first alternate. Words
after the separator have a budget of five moves. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def decodePackedWord (word : String) : Option (List Turn) :=
  word.toList.mapM fun c =>
    if 'A' ≤ c ∧ c ≤ 'R' then turns[c.toNat - 'A'.toNat]? else none

def decodePackedWords (line : String) : Option (List (List Turn)) :=
  ((line.splitOn " ").filter fun w => !w.isEmpty).mapM decodePackedWord

def decodePackedEntryJob (line : String) : Option PackedEntryJob := do
  let [left, right] := line.splitOn "|" | none
  let base :: primary :: early ← decodePackedWords left | none
  let late ← decodePackedWords right
  return ⟨base, primary, early, late⟩

def depthFourJobs : List PackedEntryJob :=
  ((include_str "OddHTMDepthFourJobs.txt").splitOn "\n").filterMap decodePackedEntryJob

def axialKeyForWord (s : PositionPerm) (key : CoverKey × TwistKey) : CoverKey × TwistKey :=
  let pieces := imagePiece s
  let pattern : PackedEdges := ⟨~~~key.1.1, key.1.1, 0, 0⟩
  let correction := shuffleMask pieces
    (familyFlipMask (fun a => orientationBit (imageFlip s⁻¹ (familyRepresentative a))) pattern) ^^^
      Network.pack (fun i => orientationBit (imageFlip s i))
  ((shuffleMask pieces (pattern.family (sourceFamily s)), shuffleMask pieces key.1.2 ^^^ correction),
    fun i => axialCornerScale s⁻¹ * extendTwists key.2 (cornerImage s i.castSucc).1)

theorem axialKeyForWord_eq (s : PositionPerm) (k : CoverKey × TwistKey) :
    axialKeyForWord s k = axialJobKey s k.1 k.2 := by
  simp only [axialKeyForWord, axialJobKey, axialJobView, axialPrepare, CoverView.prepare,
    PreparedCoverView.key, coverView, maskLookup_table]
  apply Prod.ext
  · rfl
  · funext i
    simp only [AxialJobView.twist, Vector.getElem_ofFn, Fin.eta]

def depthFourOrbitKeys (job : PackedEntryJob) : List JobIndex :=
  let key := jobKey job.base
  axialSymmetries.map fun s => jobIndex (axialKeyForWord s key)

def depthFourJobKeys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (depthFourJobs.flatMap depthFourOrbitKeys)

def checkDepthFourJobDepth : Bool :=
  (depthFourJobs.all fun job => job.base.length == 4) &&
    (wordsThrough 3).all fun w => !(depthFourJobKeys.contains (compactPhase w).index)

set_option maxRecDepth 8192 in
theorem depthFourJobCount_checked :
    depthFourJobs.length = 92 ∧ depthFourJobKeys.size = 1316 ∧ checkDepthFourJobDepth = true := by
  decide +native

set_option maxRecDepth 8192 in
theorem depthFourJobs_checked :
    let layers := consecutivePhaseTwoLayers 15
    packedEntryJobsCheck depthFourJobs 4 5 layers.1 layers.2 = true := by
  decide +native

theorem depthFour_job_solved (job : PackedEntryJob) (hj : job ∈ depthFourJobs)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action job.base)) :
    SolvedBy 20 g := by
  have h := depthFourJobs_checked
  simp only [consecutivePhaseTwoLayers_eq] at h
  exact packedEntryJobsCheck_sound (phaseTwoLayer_sound 16) (phaseTwoLayer_sound 15)
    (by decide) h hj hg hphase

theorem depthFour_key_solved (w : List Turn)
    (h : depthFourJobKeys.contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [depthFourJobKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨job, hj, ho⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, hk⟩ := List.mem_map.mp ho
  rw [axialKeyForWord_eq] at hk
  exact solvedBy_of_axialJobKey hs (jobIndex_injective hk) fun g hg hp =>
    depthFour_job_solved job hj (g := g) hg hp

end Rubik.Cube.Odd.HTM
