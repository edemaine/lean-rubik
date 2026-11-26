module

public import Rubik.OddHTMKernelFiveTurnMPDILKey
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryData
import Mathlib.Tactic

/-! The canonical MHBNG representative is a distinct exact five-turn case. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate PairedBitmap.Routed

set_option maxRecDepth 8192

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys shallowRosterKeys

theorem depthFiveMHBNG_exact_key :
    depthFiveMHBNGCanonicalKey ∈ fiveTurnRosterKeys \ shallowRosterKeys := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fiveTurnRosterKeys_iff _).mpr
    exact ⟨depthFiveMHBNGCanonicalKey_mem, depthFiveMHBNGCanonicalWord.map turnAt, by decide, rfl⟩
  · intro shallow
    have rank := rank_mem_shallowRosterRanks shallow
    rw [depthFiveMHBNGCanonicalKey_rank] at rank
    exact (by decide +kernel : 116455401 ∉ shallowRosterRanks) rank

theorem depthFiveMHBNG_not_mem_fiveTurnColumnKeysWithMPDIL :
    depthFiveMHBNGCanonicalKey ∉ fiveTurnColumnKeysWithMPDIL := by
  intro member
  rcases Finset.mem_insert.mp member with mpdil | known
  · have address := congrArg (fun key : ValidJobKey => key.rank.val) mpdil
    rw [depthFiveMHBNGCanonicalKey_rank, depthFiveMPDILCanonicalKey_rank] at address
    exact (by decide : (116455401 : Nat) ≠ 1406593013) address
  · have rank := List.mem_map_of_mem (f := fun key : ValidJobKey => key.rank.val)
      (List.mem_toFinset.mp known : depthFiveMHBNGCanonicalKey ∈ fiveTurnColumnKeyList)
    rw [depthFiveMHBNGCanonicalKey_rank] at rank
    have absent : 116455401 ∉ fiveTurnColumnKeyList.map (fun key => key.rank.val) := by
      simp only [fiveTurnColumnKeyList, List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank,
        depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
        depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
      decide +kernel
    exact absent rank

def fiveTurnColumnKeysWithMHBNG : Finset ValidJobKey :=
  insert depthFiveMHBNGCanonicalKey fiveTurnColumnKeysWithMPDIL

theorem fiveTurnColumnKeysWithMHBNG_subset : fiveTurnColumnKeysWithMHBNG ⊆ fiveTurnRosterKeys \ shallowRosterKeys :=
  Finset.insert_subset depthFiveMHBNG_exact_key fiveTurnColumnKeysWithMPDIL_subset

theorem fiveTurnColumnKeysWithMHBNG_card : fiveTurnColumnKeysWithMHBNG.card = 12 := by
  rw [fiveTurnColumnKeysWithMHBNG, Finset.card_insert_of_notMem depthFiveMHBNG_not_mem_fiveTurnColumnKeysWithMPDIL,
    fiveTurnColumnKeysWithMPDIL_card]

theorem fiveTurnRoster_without_columnKeysWithMHBNG_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeysWithMHBNG).card = 2128 :=
  card_sdiff_from_counts _ _ fiveTurnColumnKeysWithMHBNG_subset fiveTurnFreshKeys_card fiveTurnColumnKeysWithMHBNG_card

end Rubik.Cube.Odd.HTM.KernelCover
