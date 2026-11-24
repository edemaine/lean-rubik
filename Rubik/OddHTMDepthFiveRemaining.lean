module

public import Rubik.OddHTMDepthFiveTargets
public import Rubik.OddHTMVerifiedCover
public meta import Rubik.OddHTMDepthFiveTargets
public meta import Rubik.OddHTMVerifiedCover
import Mathlib.Tactic

/-! The remaining five-turn cosets have an explicit finite list of representatives. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def remainingDepthFiveTargets : List (List Turn) :=
  DepthFiveTargets.representatives.filter fun w =>
    !(verifiedDiameterKeys.contains (compactPhase w).index)

set_option maxRecDepth 8192 in
theorem remainingDepthFiveTargets_count : remainingDepthFiveTargets.length = 1786 := by
  decide +native

theorem solvedBy_of_verifiedDiameterPhase {g : PositionPerm} (hg : g ∈ cubeGroup)
    (h : verifiedDiameterKeys.contains (jobIndex (decodeJobKey (phaseOne g))) = true) :
    SolvedBy 20 g := by
  obtain ⟨w, hw⟩ := cubeGroup_word hg
  rw [← hw, decodeJobKey_word] at h
  exact hw ▸ solvedBy_of_verifiedDiameterKeys w h

/-- To finish the bound at depth twenty, check the remaining five-turn
representatives and the selected canonical cosets with no entry of at most five turns. -/
theorem diameter20_of_remainingDepthFive_and_deeper
    (hfive : ∀ v ∈ remainingDepthFiveTargets, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hdeeper : ∀ w : List Turn, publishedCover.selected (jobKey w).1 = true →
      verifiedDiameterKeys.contains (jobIndex (jobKey w)) = false →
      (∀ a ∈ axialSymmetries,
        publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 = true →
        jobOrder (jobKey w) ≤ jobOrder (axialJobKey a (jobKey w).1 (jobKey w).2)) →
      (∀ entry : List Turn, entry.length ≤ 5 →
        phaseOne (eval action entry * eval action w) ≠ phaseOne 1) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter20_of_unverified_canonical_cosets
  intro w hsel hunknown hleast
  by_cases h : ∃ entry : List Turn, entry.length ≤ 5 ∧
      phaseOne (eval action entry * eval action w) = phaseOne 1
  · obtain ⟨entry, hlen, hentry⟩ := h
    refine DepthFiveTargets.solvedBy_of_entries ?_ w entry hlen hentry hsel
    intro v hv g hg hphase
    cases hk : verifiedDiameterKeys.contains (jobIndex (jobKey v)) with
    | false =>
      apply hfive v (List.mem_filter.mpr ⟨hv, ?_⟩) g hg hphase
      simp only [compactPhase_index, hk, Bool.not_false]
    | true =>
      apply solvedBy_of_verifiedDiameterPhase hg
      rwa [hphase, decodeJobKey_word]
  · exact hdeeper w hsel hunknown hleast fun entry he hs => h ⟨entry, he, hs⟩

end Rubik.Cube.Odd.HTM
