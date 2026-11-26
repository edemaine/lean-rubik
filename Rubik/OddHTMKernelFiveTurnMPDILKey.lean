module

public import Rubik.OddHTMKernelFiveTurnColumnKeys
public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

/-! Locate the prepared MPDIL coset among the remaining exact five-turn cases. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate PairedBitmap.Routed

set_option maxRecDepth 8192

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys shallowRosterKeys

theorem depthFiveMPDIL_exact_key :
    depthFiveMPDILCanonicalKey ∈ fiveTurnRosterKeys \ shallowRosterKeys := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fiveTurnRosterKeys_iff _).mpr
    exact ⟨depthFiveMPDILCanonicalKey_mem, depthFiveMPDILCanonicalWord.map turnAt, by decide, rfl⟩
  · intro shallow
    have rank := rank_mem_shallowRosterRanks shallow
    rw [depthFiveMPDILCanonicalKey_rank] at rank
    exact (by decide +kernel : 1406593013 ∉ shallowRosterRanks) rank

theorem depthFiveMPDIL_not_mem_fiveTurnColumnKeys : depthFiveMPDILCanonicalKey ∉ fiveTurnColumnKeys := by
  intro member
  have keys : depthFiveMPDILCanonicalKey ∈ fiveTurnColumnKeyList := List.mem_toFinset.mp member
  have rank : depthFiveMPDILCanonicalKey.rank.val ∈ fiveTurnColumnKeyList.map (fun key => key.rank.val) :=
    List.mem_map_of_mem keys
  rw [depthFiveMPDILCanonicalKey_rank] at rank
  have absent : 1406593013 ∉ fiveTurnColumnKeyList.map (fun key => key.rank.val) := by
    simp only [fiveTurnColumnKeyList, List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank,
      depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
      depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
    decide +kernel
  exact absent rank

def fiveTurnColumnKeysWithMPDIL : Finset ValidJobKey :=
  insert depthFiveMPDILCanonicalKey fiveTurnColumnKeys

theorem fiveTurnColumnKeysWithMPDIL_subset : fiveTurnColumnKeysWithMPDIL ⊆ fiveTurnRosterKeys \ shallowRosterKeys :=
  Finset.insert_subset depthFiveMPDIL_exact_key fiveTurnColumnKeys_subset

theorem fiveTurnColumnKeysWithMPDIL_card : fiveTurnColumnKeysWithMPDIL.card = 11 := by
  rw [fiveTurnColumnKeysWithMPDIL, Finset.card_insert_of_notMem depthFiveMPDIL_not_mem_fiveTurnColumnKeys,
    fiveTurnColumnKeys_card]

theorem fiveTurnRoster_without_columnKeysWithMPDIL_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeysWithMPDIL).card = 2129 :=
  card_sdiff_from_counts _ _ fiveTurnColumnKeysWithMPDIL_subset fiveTurnFreshKeys_card fiveTurnColumnKeysWithMPDIL_card

end Rubik.Cube.Odd.HTM.KernelCover
