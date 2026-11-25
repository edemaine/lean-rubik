module

public import Rubik.OddHTMKernelANPrefixCensus
public import Rubik.OddHTMJobReachable
import Mathlib.Tactic

/-! The recorded shallow addresses are exactly the keys in the certified batches. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

attribute [local irreducible] canonicalJobs

def shallowRosterRanks : List Nat := [
  0, 4479264, 4479382, 4479384, 4479390, 4479408, 4479678, 4479975, 4485565, 4501080,
  4804845, 5318856, 5318948, 5318952, 5318964, 5319000, 5319054, 5319135, 5319972, 5329992,
  5601663, 6448275, 6736176, 13443736, 13448136, 13459051, 13463451, 13511712, 14067192, 14067294,
  14067434, 14067438, 14067450, 14067486, 14067759, 14093250, 14559132, 14559834, 14562019, 14566419,
  14575149, 14626821, 15678850, 15783582, 16315188, 41578967, 41738391, 49868407, 50429656, 53891661,
  54947256, 58844566, 59404402, 111976425, 118789728, 120934377, 122093542, 142490676, 142506774, 142507062,
  151239773, 151449673, 151487274, 151502617, 151697452, 336835369, 336835483, 336835591, 336835642, 336836175,
  340446113, 340697635, 341279467, 341279575, 341280159, 353883202, 354998626, 355005944, 360144034, 368117434,
  368452817, 368457136, 377393282, 377395387, 377398285, 377501902, 386527755, 386667781, 386671432, 386737710,
  390274144, 390830104, 390847609, 390971141, 390971575, 390975448, 391110841, 391216600, 394998064, 395379583,
  395589319, 395624389, 395629384, 399796352, 399859279, 399897269, 399929749, 399933400, 399964819, 451473270,
  452097705, 452352303, 460286072, 460286797, 460846802, 461056382, 461094303, 469308958, 469638196, 469653487,
  470442705, 471572088, 475123579, 475124299, 475124566, 479294369, 479309694, 479568337, 479568543, 498465843,
  498466569, 499765494, 499765497, 506484121, 507423793, 507423795, 515164732, 516259590, 516422401, 516562485,
  516802461, 516907761, 516912549, 520829050, 520861879, 520861940, 520866241, 521005481, 525216977, 525447268,
  525484457, 525520177, 527751133, 528671644, 529679113, 529681300, 529681822, 529735957, 529819892, 529820053,
  529824453, 529859329, 532055149, 534134383, 534175603, 534175819, 534210889, 534216040, 534266305, 534281506,
  534286024, 534299030, 534823990, 536773999, 536774002, 561050648, 563502418, 563506693, 563696692, 879180200,
  902982698, 903771170, 908242064, 908243459, 908243594, 908243603, 908372512, 908617456, 908774938, 908774947,
  909071624, 909098332, 909142397, 909176626, 909177328, 937284767, 938509324, 1406400557, 1409880074, 1409895383,
  1410000359, 1429971062, 1430091437
]

noncomputable def keysBeyondShallow : Finset ValidJobKey :=
  keysBeyondAHPrefix \ anPrefixCanonicalKeys

noncomputable def shallowRosterKeys : Finset ValidJobKey := canonicalJobs \ keysBeyondShallow

theorem keysBeyondShallow_card : keysBeyondShallow.card = 55882093 :=
  canonicalKeysBeyondANPrefix_card

theorem keysBeyondShallow_subset : keysBeyondShallow ⊆ canonicalJobs := by
  unfold keysBeyondShallow keysBeyondAHPrefix keysBeyondAMPrefix keysBeyondAGPrefix
  intro k h
  iterate 7 have h := (Finset.mem_sdiff.mp h).1
  exact h

theorem shallowRosterKeys_card : shallowRosterKeys.card = 203 := by
  exact card_sdiff_from_counts canonicalJobs keysBeyondShallow keysBeyondShallow_subset
    canonicalJobs_card keysBeyondShallow_card

private theorem earlierRanks_in_roster : recordedEarlierPrefixRanks.all shallowRosterRanks.contains = true := by
  decide +kernel

private theorem amRanks_in_roster (i : Fin 95) :
    shallowRosterRanks.contains (amPrefixCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel

private theorem ahRanks_in_roster (i : Fin 21) :
    shallowRosterRanks.contains (ahPrefixCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel

private theorem anRanks_in_roster (i : Fin 5) :
    shallowRosterRanks.contains (anPrefixCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel


theorem rank_mem_shallowRosterRanks {k : ValidJobKey} (member : k ∈ shallowRosterKeys) :
    k.rank.val ∈ shallowRosterRanks := by
  obtain ⟨canonical, excluded⟩ := Finset.mem_sdiff.mp member
  by_contra missing
  have prior : recordedEarlierPrefixRanks.contains k.rank.val = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have found := List.all_eq_true.mp earlierRanks_in_roster _ (List.contains_iff_mem.mp hit)
    exact missing (List.contains_iff_mem.mp found)
  have beyondAG := mem_keysBeyondAGPrefix_of_checked_rank canonical (by
    unfold checkBeyondAGPrefixRank
    rw [prior]
    rfl)
  have noAM : k ∉ amPrefixCanonicalKeys := by
    intro hit
    obtain ⟨i, rfl⟩ := (mem_amPrefixCanonicalKeys k).mp hit
    apply missing
    rw [amPrefixCanonicalKey_rank]
    exact List.contains_iff_mem.mp (amRanks_in_roster i)
  have noAH : k ∉ ahPrefixCanonicalKeys := by
    intro hit
    obtain ⟨i, rfl⟩ := (mem_ahPrefixCanonicalKeys k).mp hit
    apply missing
    rw [ahPrefixCanonicalKey_rank]
    exact List.contains_iff_mem.mp (ahRanks_in_roster i)
  have noAN : k ∉ anPrefixCanonicalKeys := by
    intro hit
    obtain ⟨i, rfl⟩ := (mem_anPrefixCanonicalKeys k).mp hit
    apply missing
    rw [anPrefixCanonicalKey_rank]
    exact List.contains_iff_mem.mp (anRanks_in_roster i)

  exact excluded (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨beyondAG, noAM⟩, noAH⟩, noAN⟩)

private theorem ranks_card : shallowRosterRanks.toFinset.card = 203 := by
  have ordered : List.IsChain (fun a b : Nat => a < b) shallowRosterRanks := by decide +kernel
  have nodup : shallowRosterRanks.Nodup :=
    (List.isChain_iff_pairwise.mp ordered).imp (fun h => Nat.ne_of_lt h)
  rw [List.toFinset_card_of_nodup nodup]
  rfl

private theorem shallowRanks_eq :
    (shallowRosterKeys.image (fun k => k.rank.val)) = shallowRosterRanks.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro rank member
    obtain ⟨k, hit, rfl⟩ := Finset.mem_image.mp member
    exact List.mem_toFinset.mpr (rank_mem_shallowRosterRanks hit)
  · rw [ranks_card, Finset.card_image_of_injective _ (by
      intro (k : ValidJobKey) l eq
      exact ValidJobKey.rank_injective (Fin.ext eq))]
    exact (le_of_eq shallowRosterKeys_card.symm)

theorem shallowRosterRanks_sound (rank : Nat) (member : rank ∈ shallowRosterRanks) :
    ∃ w : List Turn, IsCanonical (jobKey w) ∧ (validWordKey w).rank.val = rank ∧
      validWordKey w ∈ shallowRosterKeys := by
  have hit : rank ∈ shallowRosterKeys.image (fun k => k.rank.val) := by
    rw [shallowRanks_eq]
    exact List.mem_toFinset.mpr member
  obtain ⟨k, hk, addr⟩ := Finset.mem_image.mp hit
  obtain ⟨word, key⟩ := exists_word_of_jobKey k
  have valid : validWordKey word = k := by
    apply ValidJobKey.rank_injective
    apply Fin.ext
    simpa only [ValidJobKey.rank_val, validWordKey_unpack] using congrArg packedJobAddress key
  have hc : validWordKey word ∈ canonicalJobs := by
    rw [valid]
    exact (Finset.mem_sdiff.mp hk).1
  have canonical := (mem_canonicalJobs _).mp hc
  rw [validWordKey_unpack] at canonical
  exact ⟨word, canonical, by simpa only [valid] using addr, by simpa only [valid] using hk⟩

end Rubik.Cube.Odd.HTM.KernelCover
