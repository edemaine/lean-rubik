module

public import Rubik.OddHTMKernelDepthFourAHAGCensus
public import Rubik.OddHTMKernelAGPrefixCanonical
import Mathlib.Tactic

/-! The AG coset bound would discharge forty-eight further canonical obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

private theorem agPrefixAddress_new (i : Fin 48) :
    (agPrefixCanonicalEntry i).address ∉ shortCanonicalRanks ∧
      (agPrefixCanonicalEntry i).address ≠ 1406400557 ∧
      (∀ j : Fin 4, (agPrefixCanonicalEntry i).address ≠ (depthFourADMCanonicalEntry j).address) ∧
      (∀ j : Fin 10, (agPrefixCanonicalEntry i).address ≠ (depthFourAHAGCanonicalEntry j).address) := by
  fin_cases i <;> decide +kernel

theorem agPrefixCanonicalKeys_subset_remaining :
    agPrefixCanonicalKeys ⊆ ((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys := by
  intro k mem
  obtain ⟨i, rfl⟩ := (mem_agPrefixCanonicalKeys k).mp mem
  obtain ⟨freshShort, freshFirst, freshADM, freshAHAG⟩ := agPrefixAddress_new i
  have hshort : agPrefixCanonicalKey i ∉ shortCanonicalKeys := by
    intro hm
    have rank := rank_mem_of_mem_shortCanonicalKeys hm
    rw [agPrefixCanonicalKey_rank] at rank
    exact freshShort rank
  have hdepth : agPrefixCanonicalKey i ∉ depthFourCanonicalKeys := by
    intro hm
    change agPrefixCanonicalKey i ∈
      insert (validWordKey (depthFourCanonicalWord.map turnAt)) depthFourADMCanonicalKeys at hm
    rcases Finset.mem_insert.mp hm with first | family
    · have ranks := congrArg (fun k : ValidJobKey => k.rank.val) first
      rw [agPrefixCanonicalKey_rank, depthFourCanonicalWord_rank] at ranks
      exact freshFirst ranks
    · obtain ⟨j, eq⟩ := (mem_depthFourADMCanonicalKeys _).mp family
      have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
      rw [agPrefixCanonicalKey_rank, depthFourADMCanonicalKey_rank] at ranks
      exact freshADM j ranks
  have hahag : agPrefixCanonicalKey i ∉ depthFourAHAGCanonicalKeys := by
    intro hm
    obtain ⟨j, eq⟩ := (mem_depthFourAHAGCanonicalKeys _).mp hm
    have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
    rw [agPrefixCanonicalKey_rank, depthFourAHAGCanonicalKey_rank] at ranks
    exact freshAHAG j ranks
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨agPrefixCanonicalKey_mem i, hshort⟩, hdepth⟩, hahag⟩

theorem canonicalKeysBeyondAGPrefix_card :
    ((((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys) \
      agPrefixCanonicalKeys).card = 55882214 := by
  rw [Finset.card_sdiff_of_subset agPrefixCanonicalKeys_subset_remaining,
    canonicalKeysBeyondAHAG_card, agPrefixCanonicalKeys_card]

theorem diameter_twenty_of_remaining_after_AG_prefix (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (ag : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    {other : Finset ValidJobKey}
    (subset : other ⊆
      (((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys) \ agPrefixCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882214 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ ((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys :=
    fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint agPrefixCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ known mem => (Finset.mem_sdiff.mp (subset mem)).2 known
  apply diameter_twenty_of_remaining_after_AHAG ball first family ahag
    (Finset.union_subset agPrefixCanonicalKeys_subset_remaining chosen)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (agPrefixCanonicalKeys_solved ag w) (solve w)
  · rw [Finset.card_union_of_disjoint separate, agPrefixCanonicalKeys_card]
    omega

end Rubik.Cube.Odd.HTM.KernelCover
