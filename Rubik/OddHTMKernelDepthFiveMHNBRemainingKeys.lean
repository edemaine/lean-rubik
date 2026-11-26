module

public import Rubik.OddHTMKernelDepthFiveMHNBKeys
public import Rubik.OddHTMKernelFiveTurnCoverExtension
import Mathlib.Tactic

/-! Locate both MHNB keys in the remaining exact-five roster. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
attribute [local irreducible] canonicalJobs shallowRosterKeys fiveTurnRosterKeys sixTurnRosterKeys

def mhnbFiveTurnKeys : Finset ValidJobKey :=
  [depthFiveMHNBICanonicalKey, depthFiveMHNBGCanonicalKey].toFinset

theorem mhnbFiveTurnKeys_card : mhnbFiveTurnKeys.card = 2 := by
  have unique : [depthFiveMHNBICanonicalKey, depthFiveMHNBGCanonicalKey].Nodup := by
    apply List.Nodup.of_map (fun key : ValidJobKey => key.rank.val)
    simp only [List.map_cons, List.map_nil, depthFiveMHNBICanonicalKey_rank, depthFiveMHNBGCanonicalKey_rank]
    decide +kernel
  exact List.toFinset_card_of_nodup unique

private theorem mhnbFiveTurnKey_split {key : ValidJobKey} (member : key ∈ mhnbFiveTurnKeys) :
    key = depthFiveMHNBICanonicalKey ∨ key = depthFiveMHNBGCanonicalKey := by
  simpa only [mhnbFiveTurnKeys, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] using member

theorem mhnbFiveTurnKeys_subset : mhnbFiveTurnKeys ⊆ remainingFiveTurnCasesAfterADPBQ := by
  intro key member
  have roster : key ∈ fiveTurnRosterKeys := by
    apply (mem_fiveTurnRosterKeys_iff key).mpr
    rcases mhnbFiveTurnKey_split member with rfl | rfl
    · exact ⟨depthFiveMHNBICanonicalKey_mem, depthFiveMHNBICanonicalWord.map turnAt, by decide, rfl⟩
    · exact ⟨depthFiveMHNBGCanonicalKey_mem, depthFiveMHNBGCanonicalWord.map turnAt, by decide, rfl⟩
  have rank : key.rank.val ∈ [120932938, 120932952] := by
    rcases mhnbFiveTurnKey_split member with rfl | rfl
    · rw [depthFiveMHNBICanonicalKey_rank]
      exact List.mem_cons_self
    · rw [depthFiveMHNBGCanonicalKey_rank]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  refine (mem_remainingFiveTurnCasesAfterADPBQ_iff key).mpr ⟨roster, ?_, ?_, ?_⟩
  · have outside : ([120932938, 120932952] : List Nat).all
        (fun n => decide (n ∉ shallowRosterRanks)) = true := by decide +kernel
    exact fun shallow => (of_decide_eq_true (List.all_eq_true.mp outside _ rank)) (rank_mem_shallowRosterRanks shallow)
  · intro covered
    have taken := List.mem_map_of_mem (f := fun k : ValidJobKey => k.rank.val) (List.mem_toFinset.mp covered)
    simp only [fiveTurnColumnKeyList, List.map_cons, List.map_nil, depthFiveMDMLMCanonicalKey_rank,
      depthFiveADMBKCanonicalKey_rank, depthFiveADMHKCanonicalKey_rank, depthFiveADMHQCanonicalKey_rank,
      depthFiveADPBQCanonicalKey_rank, depthFiveAPCQICanonicalKey_rank] at taken
    have outside : ([120932938, 120932952] : List Nat).all (fun n => decide
        (n ∉ [399912388, 1409985050, 1410210311, 1409897570, 1409965367,
          14077889, 13448838, 5345307, 6720921, 4505442])) = true := by decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp outside _ rank)) taken
  · intro same
    rw [same, depthFiveMBKBMCanonicalKey_rank] at rank
    exact (by decide : 4478976 ∉ [120932938, 120932952]) rank

theorem mhnbFiveTurnKeys_solved_of_family
    (cover : ∀ (m : Fin 2) g, g ∈ cubeGroup → phaseOne g = phaseOne (mhnbFamilyPosition m) → SolvedBy 20 g)
    (word : List Turn) (member : validWordKey word ∈ mhnbFiveTurnKeys) : SolvedBy 20 (eval action word) := by
  rcases mhnbFiveTurnKey_split member with same | same
  · exact depthFiveMHNBICanonicalKey_solved (cover 0) word same
  · exact depthFiveMHNBGCanonicalKey_solved (cover 1) word same

end Rubik.Cube.Odd.HTM.KernelCover
