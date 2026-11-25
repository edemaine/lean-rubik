module

public import Rubik.OddHTMKernelFiveTurnRosterWords
public import Rubik.OddHTMKernelRosterExtension
public import Rubik.OddHTMKernelFourTurnAxial
public import Rubik.OddHTMKernelFourTurnRoster
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart0
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart1
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart2
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart3
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart4
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart5
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart6
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart7
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart8
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart9
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart10
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart11
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart12
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart13
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart14
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart15
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart16
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart17
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart18
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart19
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart20
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart21
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart22
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart23
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart24
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart25
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart26
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart27
public import Rubik.OddHTMKernelFiveTurnRosterExtensionPart28
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-! The canonical roster through five turns follows from extending the
four-turn axial representatives by one face turn. -/

attribute [local irreducible] canonicalJobs

def fiveTurnExtensionRows : List (List (Fin 18) × Nat) :=
  fiveTurnExtensionRows0 ++
  fiveTurnExtensionRows1 ++
  fiveTurnExtensionRows2 ++
  fiveTurnExtensionRows3 ++
  fiveTurnExtensionRows4 ++
  fiveTurnExtensionRows5 ++
  fiveTurnExtensionRows6 ++
  fiveTurnExtensionRows7 ++
  fiveTurnExtensionRows8 ++
  fiveTurnExtensionRows9 ++
  fiveTurnExtensionRows10 ++
  fiveTurnExtensionRows11 ++
  fiveTurnExtensionRows12 ++
  fiveTurnExtensionRows13 ++
  fiveTurnExtensionRows14 ++
  fiveTurnExtensionRows15 ++
  fiveTurnExtensionRows16 ++
  fiveTurnExtensionRows17 ++
  fiveTurnExtensionRows18 ++
  fiveTurnExtensionRows19 ++
  fiveTurnExtensionRows20 ++
  fiveTurnExtensionRows21 ++
  fiveTurnExtensionRows22 ++
  fiveTurnExtensionRows23 ++
  fiveTurnExtensionRows24 ++
  fiveTurnExtensionRows25 ++
  fiveTurnExtensionRows26 ++
  fiveTurnExtensionRows27 ++
  fiveTurnExtensionRows28

private theorem fiveTurnExtensionRows_words : fiveTurnExtensionRows.map Prod.fst = fourTurnAxialWords := by
  decide +kernel

private theorem fiveTurnExtensionRows_checked : fiveTurnExtensionRows.all checkFiveTurnExtensionRow = true := by
  simp only [fiveTurnExtensionRows, List.all_append, Bool.and_self,
    fiveTurnExtensionRows0_checked,
    fiveTurnExtensionRows1_checked,
    fiveTurnExtensionRows2_checked,
    fiveTurnExtensionRows3_checked,
    fiveTurnExtensionRows4_checked,
    fiveTurnExtensionRows5_checked,
    fiveTurnExtensionRows6_checked,
    fiveTurnExtensionRows7_checked,
    fiveTurnExtensionRows8_checked,
    fiveTurnExtensionRows9_checked,
    fiveTurnExtensionRows10_checked,
    fiveTurnExtensionRows11_checked,
    fiveTurnExtensionRows12_checked,
    fiveTurnExtensionRows13_checked,
    fiveTurnExtensionRows14_checked,
    fiveTurnExtensionRows15_checked,
    fiveTurnExtensionRows16_checked,
    fiveTurnExtensionRows17_checked,
    fiveTurnExtensionRows18_checked,
    fiveTurnExtensionRows19_checked,
    fiveTurnExtensionRows20_checked,
    fiveTurnExtensionRows21_checked,
    fiveTurnExtensionRows22_checked,
    fiveTurnExtensionRows23_checked,
    fiveTurnExtensionRows24_checked,
    fiveTurnExtensionRows25_checked,
    fiveTurnExtensionRows26_checked,
    fiveTurnExtensionRows27_checked,
    fiveTurnExtensionRows28_checked]

private theorem fiveTurnExtensionHints {v : List (Fin 18)} (mem : v ∈ fourTurnAxialWords) (a : Fin 18) :
    ∃ code, checkShallowRosterHint fiveTurnRosterRanks (v ++ [a]) code = true := by
  rw [← fiveTurnExtensionRows_words] at mem
  obtain ⟨⟨word, packed⟩, used, eq⟩ := List.mem_map.mp mem
  have row := List.all_eq_true.mp fiveTurnExtensionRows_checked (word,packed) used
  have check := List.all_eq_true.mp row a (List.mem_finRange a)
  change word = v at eq
  subst word
  exact ⟨fiveTurnExtensionHint packed a, check⟩

theorem fiveTurnRosterRank_includes (w : List Turn) (short : w.length ≤ 5)
    (canonical : IsCanonical (jobKey w)) : (validWordKey w).rank.val ∈ fiveTurnRosterRanks := by
  apply roster_of_one_turn_extensions (representatives := fourTurnAxialWords)
    (ranks := fiveTurnRosterRanks) (P := fun k => k.rank.val ∈ fiveTurnRosterRanks)
    (depth := 4) fourTurnAxialWords_sound _ _ (fun v h a => fiveTurnExtensionHints h a) w short canonical
  · intro rank belongs
    obtain ⟨v, _, canon, address⟩ := fiveTurnRosterRanks_word belongs
    exact ⟨v, canon, address, address.symm ▸ belongs⟩
  · have rank : (validWordKey ([] : List Turn)).rank.val = 0 :=
      PairedBitmap.Routed.rank_of_checked_address (w := []) (by decide +kernel)
    rw [rank]
    exact List.mem_append_left _ (by decide +kernel : 0 ∈ shallowRosterRanks)

noncomputable def fiveTurnRosterKeys : Finset ValidJobKey :=
  canonicalJobs.filter fun key => key.rank.val ∈ fiveTurnRosterRanks

attribute [local irreducible] fiveTurnRosterRanks

theorem mem_fiveTurnRosterKeys_iff (k : ValidJobKey) :
    k ∈ fiveTurnRosterKeys ↔ k ∈ canonicalJobs ∧ ∃ w : List Turn, w.length ≤ 5 ∧ validWordKey w = k := by
  rw [fiveTurnRosterKeys, Finset.mem_filter]
  apply and_congr_right
  intro canonical
  constructor
  · intro rank
    obtain ⟨w, length, _, address⟩ := fiveTurnRosterRanks_word rank
    exact ⟨w, length, ValidJobKey.rank_injective (Fin.ext address)⟩
  · rintro ⟨w, length, rfl⟩
    have canon := (mem_canonicalJobs (validWordKey w)).mp canonical
    rw [validWordKey_unpack] at canon
    exact fiveTurnRosterRank_includes w length canon

theorem fiveTurnRosterKeys_card : fiveTurnRosterKeys.card = 2343 := by
  have images : fiveTurnRosterKeys.image (fun key => key.rank.val) = fiveTurnRosterRanks.toFinset := by
    ext r
    rw [List.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨k, member, rfl⟩
      exact (Finset.mem_filter.mp member).2
    · intro rank
      obtain ⟨w, _, canonical, address⟩ := fiveTurnRosterRanks_word rank
      have canon : validWordKey w ∈ canonicalJobs := (mem_canonicalJobs (validWordKey w)).mpr
        (by rwa [validWordKey_unpack])
      exact ⟨validWordKey w, Finset.mem_filter.mpr ⟨canon, address.symm ▸ rank⟩, address⟩
  rw [← Finset.card_image_of_injective fiveTurnRosterKeys (f := fun key => key.rank.val)
    (fun _ _ equal => ValidJobKey.rank_injective (Fin.ext equal)), images]
  exact fiveTurnRosterRanks_card

attribute [local irreducible] fiveTurnRosterKeys shallowRosterKeys

theorem fiveTurnRosterKeys_subset : fiveTurnRosterKeys ⊆ canonicalJobs :=
  fun _ h => (mem_fiveTurnRosterKeys_iff _).mp h |>.1

theorem shallowRosterKeys_subset_fiveTurn : shallowRosterKeys ⊆ fiveTurnRosterKeys := by
  intro k hk
  obtain ⟨canonical, w, short, key⟩ := (mem_shallowRosterKeys_iff k).mp hk
  exact (mem_fiveTurnRosterKeys_iff k).mpr ⟨canonical, w, short.trans (by decide), key⟩

noncomputable def keysBeyondFiveTurnRoster : Finset ValidJobKey := canonicalJobs \ fiveTurnRosterKeys

theorem keysBeyondFiveTurnRoster_card : keysBeyondFiveTurnRoster.card = 55879953 :=
  card_sdiff_from_counts canonicalJobs fiveTurnRosterKeys fiveTurnRosterKeys_subset
    canonicalJobs_card fiveTurnRosterKeys_card

theorem fiveTurnFreshKeys_card : (fiveTurnRosterKeys \ shallowRosterKeys).card = 2140 :=
  card_sdiff_from_counts fiveTurnRosterKeys shallowRosterKeys shallowRosterKeys_subset_fiveTurn
    fiveTurnRosterKeys_card shallowRosterKeys_card

end Rubik.Cube.Odd.HTM.KernelCover
