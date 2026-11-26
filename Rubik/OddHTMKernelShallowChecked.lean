module

public import Rubik.OddHTMKernelBeyondFive
public import Rubik.OddHTMKernelShortPrefixChecked
public import Rubik.OddHTMKernelDepthFourColumnChecked
public import Rubik.OddHTMKernelDepthFourADMColumnChecked
public import Rubik.OddHTMKernelDepthFourAHAGColumnChecked

/-! Assemble the checked covers for all canonical cosets reachable within four moves. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

attribute [local irreducible] canonicalJobs shallowRosterKeys keysBeyondShallow

private theorem shallowRosterKeys_solved
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (w : List Turn) (shallow : validWordKey w ∈ shallowRosterKeys) : SolvedBy 20 (eval action w) := by
  by_cases earlier : validWordKey w ∈ shortAndPrefixCanonicalKeys
  · exact solvedBy_twenty_of_short_or_prefix_canonical_key w earlier
  by_cases depthFour : validWordKey w ∈ depthFourCanonicalKeys
  · change validWordKey w ∈ insert (validWordKey (depthFourCanonicalWord.map turnAt))
      depthFourADMCanonicalKeys at depthFour
    exact (Finset.mem_insert.mp depthFour).elim
      (depthFourCanonicalWord_solved first w) (depthFourADMCanonicalKeys_solved family w)
  by_cases inAHAG : validWordKey w ∈ depthFourAHAGCanonicalKeys
  · exact depthFourAHAGCanonicalKeys_solved ahag w inAHAG
  simp only [shortAndPrefixCanonicalKeys, Finset.mem_union, not_or] at earlier
  obtain ⟨⟨⟨⟨short, inAG⟩, inAM⟩, inAH⟩, inAN⟩ := earlier
  unfold shallowRosterKeys at shallow
  obtain ⟨canonical, excluded⟩ := Finset.mem_sdiff.mp shallow
  exfalso
  apply excluded
  unfold keysBeyondShallow keysBeyondAHPrefix keysBeyondAMPrefix keysBeyondAGPrefix
  simp only [Finset.mem_sdiff, canonical, short, depthFour, inAHAG, inAG, inAM, inAH, inAN, not_false_eq_true, and_self]

/-- Every selected canonical coset with an entry of at most four turns has a twenty-turn solution. -/
theorem solvedBy_twenty_of_shallow_canonical_key (w : List Turn)
    (member : validWordKey w ∈ shallowRosterKeys) : SolvedBy 20 (eval action w) := by
  refine shallowRosterKeys_solved ?_ ?_ ?_ w member
  · intro _ reachable phase
    exact depthFourCoset_solved_using_shared_columns reachable phase
  · intro last _ reachable phase
    exact depthFourADM_solved_using_shared_columns last reachable phase
  · intro family _ reachable phase
    exact depthFourAHAG_solved_using_shared_columns family reachable phase


theorem diameter_twenty_of_five_turn_cases_and_deeper
    (five : ∀ w : List Turn, validWordKey w ∈ fiveTurnRosterKeys \ shallowRosterKeys → SolvedBy 20 (eval action w))
    (deep : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 5 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) :
    OuterDiameterLE 20 := by
  refine diameter_of_canonical_job_count canonicalJobs Finset.Subset.rfl (fun w member => ?_) le_rfl
  by_cases beyond : validWordKey w ∈ keysBeyondShallow
  · exact solveBeyondShallow_of_five_and_deeper five deep w beyond
  · apply solvedBy_twenty_of_shallow_canonical_key w
    unfold shallowRosterKeys
    exact Finset.mem_sdiff.mpr ⟨member, beyond⟩

end Rubik.Cube.Odd.HTM.KernelCover
