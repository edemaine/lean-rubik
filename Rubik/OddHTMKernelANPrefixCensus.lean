module

public import Rubik.OddHTMKernelAHPrefixCensus
public import Rubik.OddHTMKernelANPrefixCanonical
import Mathlib.Tactic

/-! The AN coset bound would discharge five further canonical obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

noncomputable def keysBeyondAHPrefix : Finset ValidJobKey :=
  keysBeyondAMPrefix \ ahPrefixCanonicalKeys

private theorem anPrefixAddress_fresh (i : Fin 5) :
    checkBeyondAGPrefixRank (anPrefixCanonicalEntry i).address = true ∧
      (∀ j : Fin 95, (anPrefixCanonicalEntry i).address ≠ (amPrefixCanonicalEntry j).address) ∧
      (∀ j : Fin 21, (anPrefixCanonicalEntry i).address ≠ (ahPrefixCanonicalEntry j).address) := by
  fin_cases i <;> decide +kernel

theorem anPrefixCanonicalKeys_subset_remaining : anPrefixCanonicalKeys ⊆ keysBeyondAHPrefix := by
  intro k mem
  obtain ⟨i, rfl⟩ := (mem_anPrefixCanonicalKeys k).mp mem
  obtain ⟨earlier, freshAM, freshAH⟩ := anPrefixAddress_fresh i
  have beyondAG : anPrefixCanonicalKey i ∈ keysBeyondAGPrefix := by
    apply mem_keysBeyondAGPrefix_of_checked_rank (anPrefixCanonicalKey_mem i)
    rwa [anPrefixCanonicalKey_rank]
  have beyondAM : anPrefixCanonicalKey i ∈ keysBeyondAMPrefix := by
    refine Finset.mem_sdiff.mpr ⟨beyondAG, ?_⟩
    intro hm
    obtain ⟨j, eq⟩ := (mem_amPrefixCanonicalKeys _).mp hm
    have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
    rw [anPrefixCanonicalKey_rank, amPrefixCanonicalKey_rank] at ranks
    exact freshAM j ranks
  refine Finset.mem_sdiff.mpr ⟨beyondAM, ?_⟩
  intro hm
  obtain ⟨j, eq⟩ := (mem_ahPrefixCanonicalKeys _).mp hm
  have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
  rw [anPrefixCanonicalKey_rank, ahPrefixCanonicalKey_rank] at ranks
  exact freshAH j ranks

theorem keysBeyondAHPrefix_card : keysBeyondAHPrefix.card = 55882098 :=
  canonicalKeysBeyondAHPrefix_card

theorem canonicalKeysBeyondANPrefix_card :
    (keysBeyondAHPrefix \ anPrefixCanonicalKeys).card = 55882093 := by
  exact card_sdiff_from_counts keysBeyondAHPrefix anPrefixCanonicalKeys
    anPrefixCanonicalKeys_subset_remaining keysBeyondAHPrefix_card anPrefixCanonicalKeys_card

theorem diameter_twenty_of_remaining_after_AN_prefix (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (ag : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    (am : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (amPrefix.map turnAt)) → SolvedBy 18 g)
    (ah : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (ahPrefix.map turnAt)) → SolvedBy 18 g)
    (an : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (anPrefix.map turnAt)) → SolvedBy 18 g)
    {other : Finset ValidJobKey}
    (subset : other ⊆ keysBeyondAHPrefix \ anPrefixCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882093 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ keysBeyondAHPrefix := fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint anPrefixCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ known mem => (Finset.mem_sdiff.mp (subset mem)).2 known
  apply diameter_twenty_of_remaining_after_AH_prefix ball first family ahag ag am ah
    (Finset.union_subset anPrefixCanonicalKeys_subset_remaining chosen)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (anPrefixCanonicalKeys_solved an w) (solve w)
  · calc
      55882098 ≤ 5 + other.card := by omega
      _ = anPrefixCanonicalKeys.card + other.card :=
        congrArg (fun n => n + other.card) anPrefixCanonicalKeys_card.symm
      _ = (anPrefixCanonicalKeys ∪ other).card := (Finset.card_union_of_disjoint separate).symm

end Rubik.Cube.Odd.HTM.KernelCover
