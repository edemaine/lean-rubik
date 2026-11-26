module

public import Rubik.OddHTMKernelFiveTurnMHBNGKey
public import Rubik.OddHTMKernelDepthFiveMHNGEntryData
import Mathlib.Tactic

/-! The three cosets using the shared MHNG column cover are distinct exact
five-turn cases in the canonical roster. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate PairedBitmap.Routed

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs fiveTurnRosterKeys shallowRosterKeys

theorem depthFiveMHNG_exact_key (i : Fin 3) :
    depthFiveMHNGCanonicalKey i ∈ fiveTurnRosterKeys \ shallowRosterKeys := by
  apply Finset.mem_sdiff.mpr
  constructor
  · apply (mem_fiveTurnRosterKeys_iff _).mpr
    exact ⟨depthFiveMHNGCanonicalKey_mem i, (depthFiveMHNGCanonicalEntry i).word.map turnAt,
      by fin_cases i <;> decide, rfl⟩
  · intro shallow
    have rank := rank_mem_shallowRosterRanks shallow
    rw [depthFiveMHNGCanonicalKey_rank] at rank
    have absent : (depthFiveMHNGCanonicalEntry i).address ∉ shallowRosterRanks := by
      fin_cases i <;> decide +kernel
    exact absent rank

def fiveTurnMHNGKeyList : List ValidJobKey :=
  [depthFiveMHNGCanonicalKey 0, depthFiveMHNGCanonicalKey 1, depthFiveMHNGCanonicalKey 2]

def fiveTurnColumnKeyListWithMHNG : List ValidJobKey :=
  fiveTurnMHNGKeyList ++ (depthFiveMHBNGCanonicalKey :: depthFiveMPDILCanonicalKey :: fiveTurnColumnKeyList)

def fiveTurnColumnKeysWithMHNG : Finset ValidJobKey :=
  fiveTurnColumnKeyListWithMHNG.toFinset

theorem fiveTurnColumnKeysWithMHNG_eq :
    fiveTurnColumnKeysWithMHNG = fiveTurnMHNGKeyList.toFinset ∪ fiveTurnColumnKeysWithMHBNG := by
  simp only [fiveTurnColumnKeysWithMHNG, fiveTurnColumnKeyListWithMHNG, List.toFinset_append,
    List.toFinset_cons, fiveTurnColumnKeysWithMHBNG, fiveTurnColumnKeysWithMPDIL, fiveTurnColumnKeys]

theorem fiveTurnColumnKeysWithMHNG_subset :
    fiveTurnColumnKeysWithMHNG ⊆ fiveTurnRosterKeys \ shallowRosterKeys := by
  rw [fiveTurnColumnKeysWithMHNG_eq]
  apply Finset.union_subset _ fiveTurnColumnKeysWithMHBNG_subset
  intro key member
  have used := List.mem_toFinset.mp member
  simp only [fiveTurnMHNGKeyList, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl
  · exact depthFiveMHNG_exact_key 0
  · exact depthFiveMHNG_exact_key 1
  · exact depthFiveMHNG_exact_key 2

theorem fiveTurnColumnKeysWithMHNG_card : fiveTurnColumnKeysWithMHNG.card = 15 := by
  have distinct : fiveTurnColumnKeyListWithMHNG.Nodup := by
    apply List.Nodup.of_map (fun key : ValidJobKey => key.rank.val)
    simp only [fiveTurnColumnKeyListWithMHNG, fiveTurnMHNGKeyList, fiveTurnColumnKeyList,
      List.map_append, List.map_cons, List.map_nil, depthFiveMHNGCanonicalKey_rank,
      depthFiveMHBNGCanonicalKey_rank, depthFiveMPDILCanonicalKey_rank, depthFiveMDMLMCanonicalKey_rank,
      depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
      depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
    decide +kernel
  rw [fiveTurnColumnKeysWithMHNG, List.toFinset_card_of_nodup distinct]
  rfl

theorem fiveTurnRoster_without_columnKeysWithMHNG_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeysWithMHNG).card = 2125 :=
  card_sdiff_from_counts _ _ fiveTurnColumnKeysWithMHNG_subset fiveTurnFreshKeys_card fiveTurnColumnKeysWithMHNG_card

end Rubik.Cube.Odd.HTM.KernelCover
