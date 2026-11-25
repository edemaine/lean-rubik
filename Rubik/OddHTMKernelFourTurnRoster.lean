module

public import Rubik.OddHTMKernelFourTurnRosterWords
public import Rubik.OddHTMKernelFourTurnRosterPart0
public import Rubik.OddHTMKernelFourTurnRosterPart1
public import Rubik.OddHTMKernelFourTurnRosterPart2
public import Rubik.OddHTMKernelFourTurnRosterPart3
public import Rubik.OddHTMKernelFourTurnRosterPart4
public import Rubik.OddHTMKernelFourTurnRosterPart5
public import Rubik.OddHTMKernelFourTurnRosterPart6
public import Rubik.OddHTMKernelFourTurnRosterPart7
public import Rubik.OddHTMKernelFourTurnRosterPart8
public import Rubik.OddHTMKernelFourTurnRosterPart9
public import Rubik.OddHTMKernelFourTurnRosterPart10
public import Rubik.OddHTMKernelFourTurnRosterPart11
public import Rubik.OddHTMKernelFourTurnRosterPart12
public import Rubik.OddHTMKernelFourTurnRosterPart13
public import Rubik.OddHTMKernelFourTurnRosterPart14
public import Rubik.OddHTMKernelFourTurnRosterPart15
public import Rubik.OddHTMKernelFourTurnRosterPart16
public import Rubik.OddHTMKernelFourTurnRosterPart17

import Mathlib.Tactic

/-! The 203 certified addresses exhaust the selected canonical words through four turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem emptyHint_checked : checkShallowRosterHint shallowRosterRanks [] zeroTurnHint = true := by
  decide +kernel

private theorem firstHint_checked : checkShallowRosterHint shallowRosterRanks [0] oneTurnHint = true := by
  decide +kernel

private theorem secondHints_checked : (List.finRange 18).all (fun a =>
    checkShallowRosterHint shallowRosterRanks [0,a] (shallowHintAt twoTurnHints a)) = true := by
  decide +kernel

private theorem thirdHints_checked (a : Fin 18) : checkThreeTurnHints a = true := by
  fin_cases a <;> decide +kernel

private theorem fourthHints_checked (a b : Fin 18) : checkFourTurnHints a b = true := by
  fin_cases a
  · exact fourTurnHints0_checked b
  · exact fourTurnHints1_checked b
  · exact fourTurnHints2_checked b
  · exact fourTurnHints3_checked b
  · exact fourTurnHints4_checked b
  · exact fourTurnHints5_checked b
  · exact fourTurnHints6_checked b
  · exact fourTurnHints7_checked b
  · exact fourTurnHints8_checked b
  · exact fourTurnHints9_checked b
  · exact fourTurnHints10_checked b
  · exact fourTurnHints11_checked b
  · exact fourTurnHints12_checked b
  · exact fourTurnHints13_checked b
  · exact fourTurnHints14_checked b
  · exact fourTurnHints15_checked b
  · exact fourTurnHints16_checked b
  · exact fourTurnHints17_checked b

private theorem tailHints_checked (tail : List (Fin 18)) (length : tail.length < 4) :
    ∃ code, checkShallowRosterHint shallowRosterRanks (0 :: tail) code = true := by
  rcases tail with _ | ⟨a, tail⟩
  · exact ⟨oneTurnHint, firstHint_checked⟩
  rcases tail with _ | ⟨b, tail⟩
  · exact ⟨_, List.all_eq_true.mp secondHints_checked a (List.mem_finRange a)⟩
  rcases tail with _ | ⟨c, tail⟩
  · exact ⟨_, List.all_eq_true.mp (thirdHints_checked a) b (List.mem_finRange b)⟩
  rcases tail with _ | ⟨d, tail⟩
  · exact ⟨_, List.all_eq_true.mp (fourthHints_checked a b) c (List.mem_finRange c)⟩
  · simp only [List.length_cons] at length
    omega

attribute [local irreducible] canonicalJobs

private theorem classify_shallow_member {k : ValidJobKey} (member : k ∈ shallowRosterKeys) :
    k ∈ canonicalJobs ∧ k ∉ keysBeyondShallow := by
  obtain ⟨selected, beyond⟩ := Finset.mem_sdiff.mp member
  exact ⟨selected, beyond⟩

attribute [local irreducible] shallowRosterKeys keysBeyondShallow

theorem mem_shallowRosterKeys_of_short_word (w : List Turn) (short : w.length ≤ 4)
    (canonical : IsCanonical (jobKey w)) : validWordKey w ∈ shallowRosterKeys :=
  shallowRoster_of_normalized_hints (ranks := shallowRosterRanks)
    (P := fun key => key ∈ shallowRosterKeys) (depth := 4)
    shallowRosterRanks_sound ⟨zeroTurnHint, emptyHint_checked⟩ tailHints_checked w short canonical

theorem mem_shallowRosterKeys_iff (key : ValidJobKey) :
    key ∈ shallowRosterKeys ↔ key ∈ canonicalJobs ∧ ∃ w : List Turn,
      w.length ≤ 4 ∧ validWordKey w = key := by
  constructor
  · intro member
    exact ⟨(classify_shallow_member (k := key) member).1, shallowRosterKeys_word (k := key) member⟩
  · rintro ⟨canonical, w, short, rfl⟩
    apply mem_shallowRosterKeys_of_short_word w short
    have hw := (mem_canonicalJobs (validWordKey w)).mp canonical
    rwa [validWordKey_unpack] at hw

theorem keysBeyondShallow_no_short_entry {w : List Turn} (mem : validWordKey w ∈ keysBeyondShallow)
    (entry : List Turn) (short : entry.length ≤ 4) :
    eval action entry * eval action w ∉ phaseStabilizer := by
  intro enters
  let v := undo inverseTurn entry
  have phase : phaseOne (eval action w) = phaseOne (eval action v) := by
    apply phaseOne_eq_iff.mpr
    rw [eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact enters
  have same : jobKey w = jobKey v := by
    simpa only [decodeJobKey_word] using congrArg decodeJobKey phase
  have keys : validWordKey w = validWordKey v := by
    apply ValidJobKey.rank_injective
    apply Fin.ext
    simpa only [ValidJobKey.rank_val, validWordKey_unpack] using congrArg packedJobAddress same
  have canonical := (mem_canonicalJobs (validWordKey w)).mp (@keysBeyondShallow_subset (validWordKey w) mem)
  have hv : IsCanonical (jobKey v) := by
    rwa [validWordKey_unpack, same] at canonical
  have shortV : v.length ≤ 4 := by simpa only [v, undo_length] using short
  have roster : validWordKey w ∈ shallowRosterKeys := by
    rw [keys]
    exact mem_shallowRosterKeys_of_short_word v shortV hv
  exact (classify_shallow_member (k := validWordKey w) roster).2 mem

theorem diameter_twenty_of_deeper_than_four (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (ag : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    (am : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (amPrefix.map turnAt)) → SolvedBy 18 g)
    (ah : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (ahPrefix.map turnAt)) → SolvedBy 18 g)
    (an : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (anPrefix.map turnAt)) → SolvedBy 18 g)
    (solve : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 4 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  have subset : keysBeyondShallow ⊆ keysBeyondAHPrefix \ anPrefixCanonicalKeys := by
    unfold keysBeyondShallow
    exact Finset.Subset.rfl
  apply diameter_twenty_of_remaining_after_AN_prefix ball first family ahag ag am ah an
    (other := keysBeyondShallow) subset
  · intro w hw
    have canonical := (mem_canonicalJobs (validWordKey w)).mp (@keysBeyondShallow_subset (validWordKey w) hw)
    rw [validWordKey_unpack] at canonical
    exact solve w canonical (keysBeyondShallow_no_short_entry (w := w) hw)
  · exact le_of_eq keysBeyondShallow_card.symm

end Rubik.Cube.Odd.HTM.KernelCover
