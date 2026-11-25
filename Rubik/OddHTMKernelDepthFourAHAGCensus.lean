module

public import Rubik.OddHTMKernelDepthFourCensus
public import Rubik.OddHTMKernelDepthFourAHAGCanonical
import Mathlib.Tactic

/-! Account for the ten-coset shared certificate in the twenty-turn reduction. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192

attribute [local irreducible] canonicalJobs

private theorem depthFourAHAGAddress_not_short (i : Fin 10) :
    (depthFourAHAGCanonicalEntry i).address ∉ shortCanonicalRanks := by
  fin_cases i <;> decide +kernel

private theorem depthFourAHAGAddress_ne_first (i : Fin 10) :
    (depthFourAHAGCanonicalEntry i).address ≠ 1406400557 := by
  fin_cases i <;> decide +kernel

private theorem depthFourAHAGAddress_ne_family (i : Fin 10) (j : Fin 4) :
    (depthFourAHAGCanonicalEntry i).address ≠ (depthFourADMCanonicalEntry j).address := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem depthFourAHAGCanonicalKeys_subset_remaining :
    depthFourAHAGCanonicalKeys ⊆ (canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys := by
  intro k mem
  obtain ⟨i, rfl⟩ := (mem_depthFourAHAGCanonicalKeys k).mp mem
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨depthFourAHAGCanonicalKey_mem i, ?_⟩, ?_⟩
  · intro short
    have rank := rank_mem_of_mem_shortCanonicalKeys short
    rw [depthFourAHAGCanonicalKey_rank] at rank
    exact depthFourAHAGAddress_not_short i rank
  · intro known
    change depthFourAHAGCanonicalKey i ∈
      insert (validWordKey (depthFourCanonicalWord.map turnAt)) depthFourADMCanonicalKeys at known
    rcases Finset.mem_insert.mp known with first | family
    · have ranks := congrArg (fun k : ValidJobKey => k.rank.val) first
      rw [depthFourAHAGCanonicalKey_rank, depthFourCanonicalWord_rank] at ranks
      exact depthFourAHAGAddress_ne_first i ranks
    · obtain ⟨j, eq⟩ := (mem_depthFourADMCanonicalKeys _).mp family
      have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
      rw [depthFourAHAGCanonicalKey_rank, depthFourADMCanonicalKey_rank] at ranks
      exact depthFourAHAGAddress_ne_family i j ranks

theorem canonicalKeysBeyondAHAG_card :
    (((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys).card = 55882262 := by
  rw [Finset.card_sdiff_of_subset depthFourAHAGCanonicalKeys_subset_remaining,
    canonicalKeysBeyondDepthFour_card, depthFourAHAGCanonicalKeys_card]

/-- The three depth-four row certificates suffice for the excluded keys. -/
theorem diameter_twenty_of_remaining_after_AHAG (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    {other : Finset ValidJobKey}
    (subset : other ⊆ ((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882262 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ (canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys :=
    fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint depthFourAHAGCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ depth mem => (Finset.mem_sdiff.mp (subset mem)).2 depth
  apply diameter_twenty_of_remaining_count ball first family
    (Finset.union_subset depthFourAHAGCanonicalKeys_subset_remaining chosen)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (depthFourAHAGCanonicalKeys_solved ahag w) (solve w)
  · rw [Finset.card_union_of_disjoint separate, depthFourAHAGCanonicalKeys_card]
    omega

end Rubik.Cube.Odd.HTM.KernelCover
