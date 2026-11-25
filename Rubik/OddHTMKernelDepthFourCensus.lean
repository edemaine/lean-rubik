module

public import Rubik.OddHTMKernelShortCanonical
public import Rubik.OddHTMKernelDepthFourFamilyCanonical
import Mathlib.Tactic

/-! Remove the five depth-four keys covered by the two row certificates from
the deeper canonical census. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192

attribute [local irreducible] canonicalJobs

def depthFourCanonicalKeys : Finset ValidJobKey :=
  insert (validWordKey (depthFourCanonicalWord.map turnAt)) depthFourADMCanonicalKeys

private theorem firstDepthFourKey_not_in_family :
    validWordKey (depthFourCanonicalWord.map turnAt) ∉ depthFourADMCanonicalKeys := by
  intro mem
  obtain ⟨i, eq⟩ := (mem_depthFourADMCanonicalKeys _).mp mem
  have rank := congrArg (fun k : ValidJobKey => k.rank.val) eq
  rw [depthFourADMCanonicalKey_rank, depthFourCanonicalWord_rank] at rank
  have different (j : Fin 4) : (depthFourADMCanonicalEntry j).address ≠ 1406400557 := by
    fin_cases j <;> decide +kernel
  exact different i rank

theorem depthFourCanonicalKeys_card : depthFourCanonicalKeys.card = 5 := by
  rw [depthFourCanonicalKeys, Finset.card_insert_of_notMem firstDepthFourKey_not_in_family,
    depthFourADMCanonicalKeys_card]

theorem depthFourCanonicalKeys_subset_deeper :
    depthFourCanonicalKeys ⊆ canonicalJobs \ shortCanonicalKeys := by
  intro k mem
  change k ∈ insert (validWordKey (depthFourCanonicalWord.map turnAt)) depthFourADMCanonicalKeys at mem
  rcases Finset.mem_insert.mp mem with first | family
  · subst k
    apply Finset.mem_sdiff.mpr
    refine ⟨depthFourCanonicalWord_mem, ?_⟩
    intro short
    have rank := rank_mem_of_mem_shortCanonicalKeys short
    rw [depthFourCanonicalWord_rank] at rank
    exact (by decide +kernel : 1406400557 ∉ shortCanonicalRanks) rank
  · obtain ⟨i, eq⟩ := (mem_depthFourADMCanonicalKeys k).mp family
    subst k
    apply Finset.mem_sdiff.mpr
    refine ⟨depthFourADMCanonicalKey_mem i, ?_⟩
    intro short
    have rank := rank_mem_of_mem_shortCanonicalKeys short
    rw [depthFourADMCanonicalKey_rank] at rank
    have deeper (j : Fin 4) : (depthFourADMCanonicalEntry j).address ∉ shortCanonicalRanks := by
      fin_cases j <;> decide +kernel
    exact deeper i rank

theorem canonicalKeysBeyondDepthFour_card :
    ((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys).card = 55882272 := by
  rw [Finset.card_sdiff_of_subset depthFourCanonicalKeys_subset_deeper,
    deeperCanonicalKeys_card, depthFourCanonicalKeys_card]

/-- The two depth-four row certificates and a counted cover of the remaining keys
suffice for the twenty-turn bound. -/
theorem diameter_twenty_of_remaining_count (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    {other : Finset ValidJobKey} (subset : other ⊆ (canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882272 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ canonicalJobs \ shortCanonicalKeys :=
    fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint depthFourCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ depth mem => (Finset.mem_sdiff.mp (subset mem)).2 depth
  apply diameter_twenty_of_counted_deeper_batch ball
    (Finset.union_subset depthFourCanonicalKeys_subset_deeper chosen)
  · intro w hw
    rcases Finset.mem_union.mp hw with depth | extra
    · change validWordKey w ∈ insert (validWordKey (depthFourCanonicalWord.map turnAt))
        depthFourADMCanonicalKeys at depth
      rcases Finset.mem_insert.mp depth with eq | mem
      · exact depthFourCanonicalWord_solved first w eq
      · exact depthFourADMCanonicalKeys_solved family w mem
    · exact solve w extra
  · rw [Finset.card_union_of_disjoint separate, depthFourCanonicalKeys_card]
    omega

end Rubik.Cube.Odd.HTM.KernelCover
