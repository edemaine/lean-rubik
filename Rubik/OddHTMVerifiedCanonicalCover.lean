module

public import Rubik.OddHTMDepthFiveRemaining
public import Rubik.OddHTMPackedCanonicalCover
public meta import Rubik.OddHTMVerifiedCover
import Mathlib.Tactic

/-! Count the canonical keys already supplied by checked certificates before
adding further cosets to the cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def verifiedDiameterRepresentatives : List (List Turn) :=
  [wordsThrough 3,
    verifiedDepthFourRepresentatives,
    depthFiveNineJobs.map PackedWindowJob.base,
    depthFivePatchedJobs.map (fun j => j.job.base),
    depthFiveProfileBatches.flatten.map (fun j => j.job.base),
    depthFiveExtendedBatches.flatten.map (fun j => j.job.base),
    depthFiveTenBatches.flatten.map (fun j => j.job.base),
    depthFiveFollowupBatches.flatten.map (fun j => j.job.base),
    depthFiveTenFollowupRepresentatives,
    depthSixSevenJobs.map (fun j => j.job.base)].flatten

set_option maxRecDepth 8192 in
private theorem verifiedDiameterRepresentatives_checked :
    (verifiedDiameterRepresentatives.all fun w =>
      verifiedDiameterKeys.contains (compactPhase w).index) = true := by
  decide +native

theorem verifiedDiameterRepresentative_solved {w : List Turn}
    (hw : w ∈ verifiedDiameterRepresentatives) (g : PositionPerm) (hg : g ∈ cubeGroup)
    (hphase : phaseOne g = phaseOne (eval action w)) : SolvedBy 20 g := by
  have h := List.all_eq_true.mp verifiedDiameterRepresentatives_checked w hw
  apply solvedBy_of_verifiedDiameterPhase hg
  rwa [hphase, decodeJobKey_word, ← compactPhase_index]

/-- The counted cover can include all representatives already checked in Lean. -/
theorem diameter20_of_additional_counted_words (words : List (List Turn))
    (hsolve : ∀ v ∈ words, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hcount : 55882296 ≤ PackedCanonical.countWords (verifiedDiameterRepresentatives ++ words)) :
    OuterDiameterLE 20 := by
  apply PackedCanonical.diameter20_of_counted_words _ ?_ hcount
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact verifiedDiameterRepresentative_solved hv
  · exact hsolve v hv

end Rubik.Cube.Odd.HTM
