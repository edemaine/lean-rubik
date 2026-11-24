module

public import Rubik.OddHTMDepthFiveRemaining
public import Rubik.OddHTMDepthSixTargets
public meta import Rubik.OddHTMDepthSixTargets
public meta import Rubik.OddHTMVerifiedCover
import Mathlib.Tactic

/-! Reduce the diameter bound to the listed entry orbits through depth six
and to selected canonical cosets whose shortest entry is longer. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def remainingDepthSixTargets : List (List Turn) :=
  DepthSixTargets.representatives.filter fun w =>
    !(verifiedDiameterKeys.contains (compactPhase w).index)

set_option maxRecDepth 8192 in
theorem remainingDepthSixTargets_count : remainingDepthSixTargets.length = 26020 := by
  decide +native

private theorem solveTargets_of_remaining {targets : List (List Turn)}
    (hsolve : ∀ v ∈ targets.filter (fun w => !(verifiedDiameterKeys.contains (compactPhase w).index)),
      ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action v) → SolvedBy 20 g) :
    ∀ v ∈ targets, ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action v) → SolvedBy 20 g := by
  intro v hv g hg hphase
  cases hk : verifiedDiameterKeys.contains (jobIndex (jobKey v)) with
  | false =>
    apply hsolve v (List.mem_filter.mpr ⟨hv, ?_⟩) g hg hphase
    simp only [compactPhase_index, hk, Bool.not_false]
  | true =>
    apply solvedBy_of_verifiedDiameterPhase hg
    rwa [hphase, decodeJobKey_word]

theorem diameter20_of_remainingDepthFive_and_six_and_deeper
    (hfive : ∀ v ∈ remainingDepthFiveTargets, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hsix : ∀ v ∈ remainingDepthSixTargets, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hdeeper : ∀ w : List Turn, publishedCover.selected (jobKey w).1 = true →
      verifiedDiameterKeys.contains (jobIndex (jobKey w)) = false →
      (∀ a ∈ axialSymmetries,
        publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 = true →
        jobOrder (jobKey w) ≤ jobOrder (axialJobKey a (jobKey w).1 (jobKey w).2)) →
      (∀ entry : List Turn, entry.length ≤ 6 →
        phaseOne (eval action entry * eval action w) ≠ phaseOne 1) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter20_of_remainingDepthFive_and_deeper hfive
  intro w hsel hunknown hleast _
  by_cases h : ∃ entry : List Turn, entry.length ≤ 6 ∧
      phaseOne (eval action entry * eval action w) = phaseOne 1
  · obtain ⟨entry, hl, he⟩ := h
    exact DepthSixTargets.solvedBy_of_entry
      (solveTargets_of_remaining (targets := DepthFiveTargets.representatives) hfive)
      (solveTargets_of_remaining (targets := DepthSixTargets.representatives) hsix) w entry hl he hsel
  · exact hdeeper w hsel hunknown hleast fun entry he hs => h ⟨entry, he, hs⟩

end Rubik.Cube.Odd.HTM
