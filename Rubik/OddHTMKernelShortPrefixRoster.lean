module

public import Rubik.OddHTMKernelANPrefixCensus

/-! Count the short canonical keys and the keys in the four prefix families. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

attribute [local irreducible] canonicalJobs

noncomputable def shortAndPrefixCanonicalKeys : Finset ValidJobKey :=
  shortCanonicalKeys ∪ agPrefixCanonicalKeys ∪ amPrefixCanonicalKeys ∪ ahPrefixCanonicalKeys ∪ anPrefixCanonicalKeys

theorem shortAndPrefixCanonicalKeys_card : shortAndPrefixCanonicalKeys.card = 188 := by
  have ag : Disjoint shortCanonicalKeys agPrefixCanonicalKeys := by
    apply Finset.disjoint_left.mpr
    intro k short inPrefix
    have outside := agPrefixCanonicalKeys_subset_remaining inPrefix
    simp only [Finset.mem_sdiff] at outside
    exact outside.1.1.2 short
  have am : Disjoint (shortCanonicalKeys ∪ agPrefixCanonicalKeys) amPrefixCanonicalKeys := by
    apply Finset.disjoint_left.mpr
    intro k earlier inPrefix
    have outside := amPrefixCanonicalKeys_subset_remaining inPrefix
    simp only [keysBeyondAGPrefix, Finset.mem_sdiff] at outside
    rcases Finset.mem_union.mp earlier with short | ag
    · exact outside.1.1.1.2 short
    · exact outside.2 ag
  have ah : Disjoint (shortCanonicalKeys ∪ agPrefixCanonicalKeys ∪ amPrefixCanonicalKeys) ahPrefixCanonicalKeys := by
    apply Finset.disjoint_left.mpr
    intro k earlier inPrefix
    have outside := ahPrefixCanonicalKeys_subset_remaining inPrefix
    simp only [keysBeyondAMPrefix, keysBeyondAGPrefix, Finset.mem_sdiff] at outside
    rcases Finset.mem_union.mp earlier with shortOrAG | am
    · rcases Finset.mem_union.mp shortOrAG with short | ag
      · exact outside.1.1.1.1.2 short
      · exact outside.1.2 ag
    · exact outside.2 am
  have an : Disjoint
      (shortCanonicalKeys ∪ agPrefixCanonicalKeys ∪ amPrefixCanonicalKeys ∪ ahPrefixCanonicalKeys)
      anPrefixCanonicalKeys := by
    apply Finset.disjoint_left.mpr
    intro k earlier inPrefix
    have outside := anPrefixCanonicalKeys_subset_remaining inPrefix
    simp only [keysBeyondAHPrefix, keysBeyondAMPrefix, keysBeyondAGPrefix, Finset.mem_sdiff] at outside
    rcases Finset.mem_union.mp earlier with earlier | ah
    · rcases Finset.mem_union.mp earlier with shortOrAG | am
      · rcases Finset.mem_union.mp shortOrAG with short | ag
        · exact outside.1.1.1.1.1.2 short
        · exact outside.1.1.2 ag
      · exact outside.1.2 am
    · exact outside.2 ah
  rw [shortAndPrefixCanonicalKeys, Finset.card_union_of_disjoint an, Finset.card_union_of_disjoint ah,
    Finset.card_union_of_disjoint am, Finset.card_union_of_disjoint ag, shortCanonicalKeys_card,
    agPrefixCanonicalKeys_card, amPrefixCanonicalKeys_card, ahPrefixCanonicalKeys_card, anPrefixCanonicalKeys_card]

end Rubik.Cube.Odd.HTM.KernelCover
