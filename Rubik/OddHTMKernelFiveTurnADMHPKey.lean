module

public import Rubik.OddHTMKernelFiveTurnMHNGKeys
public import Rubik.OddHTMKernelDepthFiveADMHPEntryData
import Mathlib.Tactic

/-! The canonical ADMHP representative is a further exact five-turn case. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate PairedBitmap.Routed

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs fiveTurnRosterKeys shallowRosterKeys

theorem depthFiveADMHP_exact_key :
    depthFiveADMHPCanonicalKey ∈ fiveTurnRosterKeys \ shallowRosterKeys := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fiveTurnRosterKeys_iff _).mpr
    exact ⟨depthFiveADMHPCanonicalKey_mem, depthFiveADMHPCanonicalWord.map turnAt, by decide, rfl⟩
  · intro shallow
    have rank := rank_mem_shallowRosterRanks shallow
    rw [depthFiveADMHPCanonicalKey_rank] at rank
    exact (by decide +kernel : 1409932562 ∉ shallowRosterRanks) rank

theorem depthFiveADMHP_not_mem_fiveTurnColumnKeysWithMHNG :
    depthFiveADMHPCanonicalKey ∉ fiveTurnColumnKeysWithMHNG := by
  intro member
  have key : depthFiveADMHPCanonicalKey ∈ fiveTurnColumnKeyListWithMHNG :=
    List.mem_toFinset.mp member
  have rank := List.mem_map_of_mem (f := fun k : ValidJobKey => k.rank.val) key
  rw [depthFiveADMHPCanonicalKey_rank] at rank
  have absent : 1409932562 ∉ fiveTurnColumnKeyListWithMHNG.map (fun k => k.rank.val) := by
    simp only [fiveTurnColumnKeyListWithMHNG, fiveTurnMHNGKeyList, fiveTurnColumnKeyList,
      List.map_append, List.map_cons, List.map_nil, depthFiveMHNGCanonicalKey_rank,
      depthFiveMHBNGCanonicalKey_rank, depthFiveMPDILCanonicalKey_rank, depthFiveMDMLMCanonicalKey_rank,
      depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
      depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
    decide +kernel
  exact absent rank

def fiveTurnColumnKeysWithADMHP : Finset ValidJobKey :=
  insert depthFiveADMHPCanonicalKey fiveTurnColumnKeysWithMHNG

theorem fiveTurnColumnKeysWithADMHP_subset :
    fiveTurnColumnKeysWithADMHP ⊆ fiveTurnRosterKeys \ shallowRosterKeys :=
  Finset.insert_subset depthFiveADMHP_exact_key fiveTurnColumnKeysWithMHNG_subset

theorem fiveTurnColumnKeysWithADMHP_card : fiveTurnColumnKeysWithADMHP.card = 16 := by
  rw [fiveTurnColumnKeysWithADMHP, Finset.card_insert_of_notMem depthFiveADMHP_not_mem_fiveTurnColumnKeysWithMHNG,
    fiveTurnColumnKeysWithMHNG_card]

theorem fiveTurnRoster_without_columnKeysWithADMHP_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeysWithADMHP).card = 2124 :=
  card_sdiff_from_counts _ _ fiveTurnColumnKeysWithADMHP_subset fiveTurnFreshKeys_card fiveTurnColumnKeysWithADMHP_card

end Rubik.Cube.Odd.HTM.KernelCover
