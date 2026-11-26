module

public import Rubik.OddHTMKernelBeyondFive
public import Rubik.OddHTMKernelDepthFiveMDMLMEntries
public import Rubik.OddHTMKernelDepthFiveAPCQIEntries
public import Rubik.OddHTMKernelDepthFiveADMBKEntryData
public import Rubik.OddHTMKernelDepthFiveADMHKEntryData
public import Rubik.OddHTMKernelDepthFiveADMHQEntryData
public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

/-! The ten distinct canonical cases with saved five-turn column certificates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate PairedBitmap.Routed

set_option maxRecDepth 8192

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys shallowRosterKeys

def fiveTurnColumnKeyList : List ValidJobKey :=
  [depthFiveMDMLMCanonicalKey, depthFiveADMBKCanonicalKey, depthFiveADMHKCanonicalKey,
    depthFiveADMHQCanonicalKey, depthFiveADPBQCanonicalKey, depthFiveAPCQICanonicalKey 0,
    depthFiveAPCQICanonicalKey 1, depthFiveAPCQICanonicalKey 2, depthFiveAPCQICanonicalKey 3,
    depthFiveAPCQICanonicalKey 4]

def fiveTurnColumnKeys : Finset ValidJobKey := fiveTurnColumnKeyList.toFinset

private theorem fiveTurnColumnKeyList_ranks :
    fiveTurnColumnKeyList.map (fun k => k.rank.val) =
      [399912388, 1409985050, 1410210311, 1409897570, 1409965367, 14077889, 13448838, 5345307, 6720921, 4505442] := by
  simp only [fiveTurnColumnKeyList, List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank,
    depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
    depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank]
  rfl

theorem fiveTurnColumnKeys_card : fiveTurnColumnKeys.card = 10 := by
  have distinct : fiveTurnColumnKeyList.Nodup := by
    apply List.Nodup.of_map (fun k : ValidJobKey => k.rank.val)
    rw [fiveTurnColumnKeyList_ranks]
    decide +kernel
  rw [fiveTurnColumnKeys, List.toFinset_card_of_nodup distinct]
  rfl

private theorem fiveTurnWord_mem (word : List (Fin 18)) (length : word.length ≤ 5)
    (canonical : validWordKey (word.map turnAt) ∈ canonicalJobs) :
    validWordKey (word.map turnAt) ∈ fiveTurnRosterKeys :=
  (mem_fiveTurnRosterKeys_iff _).mpr ⟨canonical, word.map turnAt, by simpa only [List.length_map] using length, rfl⟩

private theorem fiveTurnColumnKeys_mem_roster {key : ValidJobKey} (member : key ∈ fiveTurnColumnKeys) :
    key ∈ fiveTurnRosterKeys := by
  have present := List.mem_toFinset.mp member
  simp only [fiveTurnColumnKeyList, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiveTurnWord_mem depthFiveMDMLMCanonicalWord (by decide) depthFiveMDMLMCanonicalKey_mem
  · exact fiveTurnWord_mem depthFiveADMBKCanonicalWord (by decide) depthFiveADMBKCanonicalKey_mem
  · exact fiveTurnWord_mem depthFiveADMHKCanonicalWord (by decide) depthFiveADMHKCanonicalKey_mem
  · exact fiveTurnWord_mem depthFiveADMHQCanonicalWord (by decide) depthFiveADMHQCanonicalKey_mem
  · exact fiveTurnWord_mem depthFiveADPBQCanonicalWord (by decide) depthFiveADPBQCanonicalKey_mem
  · exact fiveTurnWord_mem (depthFiveAPCQICanonicalEntry 0).word (by decide) (depthFiveAPCQICanonicalKey_mem 0)
  · exact fiveTurnWord_mem (depthFiveAPCQICanonicalEntry 1).word (by decide) (depthFiveAPCQICanonicalKey_mem 1)
  · exact fiveTurnWord_mem (depthFiveAPCQICanonicalEntry 2).word (by decide) (depthFiveAPCQICanonicalKey_mem 2)
  · exact fiveTurnWord_mem (depthFiveAPCQICanonicalEntry 3).word (by decide) (depthFiveAPCQICanonicalKey_mem 3)
  · exact fiveTurnWord_mem (depthFiveAPCQICanonicalEntry 4).word (by decide) (depthFiveAPCQICanonicalKey_mem 4)

private theorem fiveTurnColumnKeyRanks_disjoint :
    (fiveTurnColumnKeyList.map (fun k => k.rank.val)).all (fun rank => decide (rank ∉ shallowRosterRanks)) = true := by
  rw [fiveTurnColumnKeyList_ranks]
  decide +kernel

theorem fiveTurnColumnKeys_subset : fiveTurnColumnKeys ⊆ fiveTurnRosterKeys \ shallowRosterKeys := by
  intro key member
  refine Finset.mem_sdiff.mpr ⟨fiveTurnColumnKeys_mem_roster member, ?_⟩
  have rank : key.rank.val ∈ fiveTurnColumnKeyList.map (fun k => k.rank.val) :=
    List.mem_map_of_mem (List.mem_toFinset.mp member)
  exact fun shallow => (of_decide_eq_true (List.all_eq_true.mp fiveTurnColumnKeyRanks_disjoint _ rank))
    (rank_mem_shallowRosterRanks shallow)

theorem fiveTurnRoster_without_columnKeys_card :
    ((fiveTurnRosterKeys \ shallowRosterKeys) \ fiveTurnColumnKeys).card = 2130 :=
  card_sdiff_from_counts _ _ fiveTurnColumnKeys_subset fiveTurnFreshKeys_card fiveTurnColumnKeys_card

end Rubik.Cube.Odd.HTM.KernelCover
