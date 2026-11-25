module

public import Rubik.OddHTMKernelAMPrefixCensus
public import Rubik.OddHTMKernelAHPrefixCanonical
import Mathlib.Tactic

/-! The AH coset bound would discharge twenty-one further canonical obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

noncomputable def keysBeyondAMPrefix : Finset ValidJobKey :=
  keysBeyondAGPrefix \ amPrefixCanonicalKeys

private theorem ahPrefixAddress_fresh (i : Fin 21) :
    checkBeyondAGPrefixRank (ahPrefixCanonicalEntry i).address = true ∧
      (∀ j : Fin 95, (ahPrefixCanonicalEntry i).address ≠ (amPrefixCanonicalEntry j).address) := by
  fin_cases i <;> decide +kernel

theorem ahPrefixCanonicalKeys_subset_remaining : ahPrefixCanonicalKeys ⊆ keysBeyondAMPrefix := by
  intro k mem
  obtain ⟨i, rfl⟩ := (mem_ahPrefixCanonicalKeys k).mp mem
  obtain ⟨earlier, fresh⟩ := ahPrefixAddress_fresh i
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_keysBeyondAGPrefix_of_checked_rank (ahPrefixCanonicalKey_mem i) ?_, ?_⟩
  · rwa [ahPrefixCanonicalKey_rank]
  · intro hm
    obtain ⟨j, eq⟩ := (mem_amPrefixCanonicalKeys _).mp hm
    have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
    rw [ahPrefixCanonicalKey_rank, amPrefixCanonicalKey_rank] at ranks
    exact fresh j ranks

theorem keysBeyondAMPrefix_card : keysBeyondAMPrefix.card = 55882119 :=
  canonicalKeysBeyondAMPrefix_card

theorem canonicalKeysBeyondAHPrefix_card :
    (keysBeyondAMPrefix \ ahPrefixCanonicalKeys).card = 55882098 := by
  exact card_sdiff_from_counts keysBeyondAMPrefix ahPrefixCanonicalKeys
    ahPrefixCanonicalKeys_subset_remaining keysBeyondAMPrefix_card ahPrefixCanonicalKeys_card

theorem diameter_twenty_of_remaining_after_AH_prefix (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (ag : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    (am : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (amPrefix.map turnAt)) → SolvedBy 18 g)
    (ah : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (ahPrefix.map turnAt)) → SolvedBy 18 g)
    {other : Finset ValidJobKey}
    (subset : other ⊆ keysBeyondAMPrefix \ ahPrefixCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882098 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ keysBeyondAMPrefix := fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint ahPrefixCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ known mem => (Finset.mem_sdiff.mp (subset mem)).2 known
  apply diameter_twenty_of_remaining_after_AM_prefix ball first family ahag ag am
    (Finset.union_subset ahPrefixCanonicalKeys_subset_remaining chosen)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (ahPrefixCanonicalKeys_solved ah w) (solve w)
  · calc
      55882119 ≤ 21 + other.card := by omega
      _ = ahPrefixCanonicalKeys.card + other.card :=
        congrArg (fun n => n + other.card) ahPrefixCanonicalKeys_card.symm
      _ = (ahPrefixCanonicalKeys ∪ other).card := (Finset.card_union_of_disjoint separate).symm

end Rubik.Cube.Odd.HTM.KernelCover
