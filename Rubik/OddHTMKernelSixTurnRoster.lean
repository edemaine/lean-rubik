module

public import Rubik.OddHTMKernelSixTurnRosterData
public import Rubik.OddHTMKernelIndexedRosterHints
public import Rubik.OddHTMKernelFiveTurnAxialData
public import Rubik.OddHTMKernelRosterExtension
import Mathlib.Tactic

/-! Assemble the selected six-turn roster from checked witnesses and one-turn extensions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem sixTurnRosterRank_zero : sixTurnRosterRank 0 = 0 := by
  decide +kernel

attribute [local irreducible] canonicalJobs sixTurnRosterWord sixTurnRosterRank fiveTurnAxialWord

def sixTurnRosterKey (i : Fin 28367) : ValidJobKey :=
  validWordKey ((sixTurnRosterWord i).map turnAt)

def sixTurnRosterKeys : Finset ValidJobKey :=
  Finset.univ.image sixTurnRosterKey

abbrev SixTurnWitnessesChecked := ∀ i : Fin 28367, checkSixTurnRosterWord i = true

abbrev FiveTurnAxialComplete :=
  ∀ w : List Turn, w.length ≤ 5 →
    ∃ v ∈ fiveTurnAxialWords, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2

abbrev SixTurnExtensionHintsChecked :=
  ∀ (base : Fin 6022) (a : Fin 18), ∃ code,
    checkIndexedRosterHint sixTurnRosterRank (fiveTurnAxialWord base ++ [a]) code = true

theorem sixTurnRosterKeys_card_of_sorted (witnesses : SixTurnWitnessesChecked)
    (sorted : StrictMono sixTurnRosterRank) : sixTurnRosterKeys.card = 28367 := by
  have key_injective : Function.Injective sixTurnRosterKey := by
    intro i j same
    have hi := (checkSixTurnRosterWord_sound (witnesses i)).2
    have hj := (checkSixTurnRosterWord_sound (witnesses j)).2
    apply sorted.injective
    exact hi.symm.trans ((congrArg (fun k : ValidJobKey => k.rank.val) same).trans hj)
  simp only [sixTurnRosterKeys, Finset.card_image_of_injective _ key_injective, Finset.card_univ, Fintype.card_fin]

private theorem sixTurnRoster_contains_empty (witnesses : SixTurnWitnessesChecked) :
    validWordKey [] ∈ sixTurnRosterKeys := by
  apply Finset.mem_image.mpr
  refine ⟨0, Finset.mem_univ _, ValidJobKey.rank_injective (Fin.ext ?_)⟩
  have addr : (validWordKey []).rank.val = 0 :=
    PairedBitmap.Routed.rank_of_checked_address (w := []) (by decide +kernel)
  exact (checkSixTurnRosterWord_sound (witnesses 0)).2.trans (sixTurnRosterRank_zero.trans addr.symm)

theorem sixTurnRosterKeys_iff_of_checked (witnesses : SixTurnWitnessesChecked)
    (prefixes : FiveTurnAxialComplete) (hints : SixTurnExtensionHintsChecked) (k : ValidJobKey) :
    k ∈ sixTurnRosterKeys ↔ k ∈ canonicalJobs ∧
      ∃ w : List Turn, w.length ≤ 6 ∧ validWordKey w = k := by
  constructor
  · intro member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
    have canon := (checkSixTurnRosterWord_sound (witnesses i)).1
    refine ⟨(mem_canonicalJobs _).mpr ?_,
      (sixTurnRosterWord i).map turnAt, by simpa only [List.length_map] using sixTurnRosterWord_length i, rfl⟩
    exact (validWordKey_unpack _).symm ▸ canon
  · rintro ⟨canonical, w, length, rfl⟩
    have canon : IsCanonical (jobKey w) := (validWordKey_unpack w) ▸ (mem_canonicalJobs _).mp canonical
    apply roster_of_one_turn_extensions (ranks := (List.finRange 28367).map sixTurnRosterRank)
      (P := (· ∈ sixTurnRosterKeys)) (depth := 5) prefixes ?_ (sixTurnRoster_contains_empty witnesses) ?_ w length canon
    · intro rank member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      obtain ⟨canonical, address⟩ := checkSixTurnRosterWord_sound (witnesses i)
      exact ⟨(sixTurnRosterWord i).map turnAt, canonical, address, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    · intro v member a
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      obtain ⟨code, check⟩ := hints i a
      exact ⟨code, (checkIndexedRosterHint_eq _ _ _).symm ▸ check⟩

end Rubik.Cube.Odd.HTM.KernelCover
