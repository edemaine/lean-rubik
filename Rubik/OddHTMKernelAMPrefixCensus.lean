module

public import Rubik.OddHTMKernelAGPrefixCensus
public import Rubik.OddHTMKernelAMPrefixCanonical
import Mathlib.Tactic

/-! The AM coset bound would discharge ninety-five further canonical obligations. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open PairedBitmap.Routed WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

private def recordedEarlierPrefixRanks : List Nat := [
  0, 399929749, 1409895383, 336835591, 475124299, 14067438, 5319000, 909177328, 13443736, 14559834,
  520866241, 520861940, 4479408, 525520177, 390971575, 395589319, 534175819, 399964819, 529819892, 1406400557,
  354998626, 1410000359, 1430091437, 1409880074, 14067192, 5319972, 4479390, 4479382, 4479384, 4479264,
  534299030, 909098332, 499765494, 499765497, 4479678, 4479975, 4804845, 5318856, 5318948, 5318952,
  5318964, 5319054, 5319135, 14067294, 14067434, 14067450, 14067486, 14067759, 15783582, 53891661,
  118789728, 120934377, 122093542, 336835369, 336835483, 336835642, 336836175, 341279467, 341279575, 377501902,
  452352303, 471572088, 475123579, 475124566, 479309694, 479568337, 498465843, 498466569, 506484121, 507423793,
  507423795, 516259590, 534266305, 534823990, 561050648, 563502418, 908242064, 908243459, 908243594, 908243603,
  937284767, 1429971062
]

private theorem earlierShortRank_recorded {rank : Nat} (mem : rank ∈ shortCanonicalRanks) :
    recordedEarlierPrefixRanks.contains rank = true := by
  have subset : shortCanonicalRanks.all recordedEarlierPrefixRanks.contains = true := by
    decide +kernel
  exact List.all_eq_true.mp subset rank mem

private theorem earlierADMRank_recorded (i : Fin 4) :
    recordedEarlierPrefixRanks.contains (depthFourADMCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel

private theorem earlierAHAGRank_recorded (i : Fin 10) :
    recordedEarlierPrefixRanks.contains (depthFourAHAGCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel

private theorem earlierAGRank_recorded (i : Fin 48) :
    recordedEarlierPrefixRanks.contains (agPrefixCanonicalEntry i).address = true := by
  fin_cases i <;> decide +kernel

private theorem amPrefixAddress_fresh (i : Fin 95) :
    recordedEarlierPrefixRanks.contains (amPrefixCanonicalEntry i).address = false := by
  fin_cases i <;> decide +kernel

private theorem amPrefixAddress_new (i : Fin 95) :
    (amPrefixCanonicalEntry i).address ∉ shortCanonicalRanks ∧
      (amPrefixCanonicalEntry i).address ≠ 1406400557 ∧
      (∀ j : Fin 4, (amPrefixCanonicalEntry i).address ≠ (depthFourADMCanonicalEntry j).address) ∧
      (∀ j : Fin 10, (amPrefixCanonicalEntry i).address ≠ (depthFourAHAGCanonicalEntry j).address) ∧
      (∀ j : Fin 48, (amPrefixCanonicalEntry i).address ≠ (agPrefixCanonicalEntry j).address) := by
  have notRecorded : recordedEarlierPrefixRanks.contains (amPrefixCanonicalEntry i).address ≠ true := by
    rw [amPrefixAddress_fresh]
    exact Bool.false_ne_true
  have firstRecorded : recordedEarlierPrefixRanks.contains 1406400557 = true := by
    decide +kernel
  refine ⟨fun h => notRecorded (earlierShortRank_recorded h), ?_, ?_, ?_, ?_⟩
  · intro h
    exact notRecorded (h ▸ firstRecorded)
  · intro j h
    exact notRecorded (h ▸ earlierADMRank_recorded j)
  · intro j h
    exact notRecorded (h ▸ earlierAHAGRank_recorded j)
  · intro j h
    exact notRecorded (h ▸ earlierAGRank_recorded j)

noncomputable def keysBeyondAGPrefix : Finset ValidJobKey :=
  (((canonicalJobs \ shortCanonicalKeys) \ depthFourCanonicalKeys) \ depthFourAHAGCanonicalKeys) \ agPrefixCanonicalKeys

theorem amPrefixCanonicalKeys_subset_remaining :
    amPrefixCanonicalKeys ⊆ keysBeyondAGPrefix := by
  intro k mem
  obtain ⟨i, rfl⟩ := (mem_amPrefixCanonicalKeys k).mp mem
  obtain ⟨freshShort, freshFirst, freshADM, freshAHAG, freshAG⟩ := amPrefixAddress_new i
  have hshort : amPrefixCanonicalKey i ∉ shortCanonicalKeys := by
    intro hm
    have rank := rank_mem_of_mem_shortCanonicalKeys hm
    rw [amPrefixCanonicalKey_rank] at rank
    exact freshShort rank
  have hdepth : amPrefixCanonicalKey i ∉ depthFourCanonicalKeys := by
    intro hm
    change amPrefixCanonicalKey i ∈
      insert (validWordKey (depthFourCanonicalWord.map turnAt)) depthFourADMCanonicalKeys at hm
    rcases Finset.mem_insert.mp hm with first | family
    · have ranks := congrArg (fun k : ValidJobKey => k.rank.val) first
      rw [amPrefixCanonicalKey_rank, depthFourCanonicalWord_rank] at ranks
      exact freshFirst ranks
    · obtain ⟨j, eq⟩ := (mem_depthFourADMCanonicalKeys _).mp family
      have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
      rw [amPrefixCanonicalKey_rank, depthFourADMCanonicalKey_rank] at ranks
      exact freshADM j ranks
  have hahag : amPrefixCanonicalKey i ∉ depthFourAHAGCanonicalKeys := by
    intro hm
    obtain ⟨j, eq⟩ := (mem_depthFourAHAGCanonicalKeys _).mp hm
    have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
    rw [amPrefixCanonicalKey_rank, depthFourAHAGCanonicalKey_rank] at ranks
    exact freshAHAG j ranks
  have hag : amPrefixCanonicalKey i ∉ agPrefixCanonicalKeys := by
    intro hm
    obtain ⟨j, eq⟩ := (mem_agPrefixCanonicalKeys _).mp hm
    have ranks := congrArg (fun k : ValidJobKey => k.rank.val) eq.symm
    rw [amPrefixCanonicalKey_rank, agPrefixCanonicalKey_rank] at ranks
    exact freshAG j ranks
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨amPrefixCanonicalKey_mem i, hshort⟩, hdepth⟩, hahag⟩, hag⟩

private theorem card_sdiff_from_counts {α : Type} [DecidableEq α] (whole removed : Finset α)
    (subset : removed ⊆ whole) {n m : Nat} (h₁ : whole.card = n) (h₂ : removed.card = m) :
    (whole \ removed).card = n - m := by
  rw [Finset.card_sdiff_of_subset subset, h₁, h₂]

theorem keysBeyondAGPrefix_card : keysBeyondAGPrefix.card = 55882214 :=
  canonicalKeysBeyondAGPrefix_card

set_option maxHeartbeats 200000 in
theorem canonicalKeysBeyondAMPrefix_card :
    (keysBeyondAGPrefix \ amPrefixCanonicalKeys).card = 55882119 := by
  exact card_sdiff_from_counts keysBeyondAGPrefix amPrefixCanonicalKeys
    amPrefixCanonicalKeys_subset_remaining keysBeyondAGPrefix_card amPrefixCanonicalKeys_card

theorem diameter_twenty_of_remaining_after_AM_prefix (ball : Phase17BallSound)
    (first : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (depthFourPosition depthFourBase) → SolvedBy 20 g)
    (family : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy 20 g)
    (ahag : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy 20 g)
    (ag : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    (am : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (amPrefix.map turnAt)) → SolvedBy 18 g)
    {other : Finset ValidJobKey}
    (subset : other ⊆ keysBeyondAGPrefix \ amPrefixCanonicalKeys)
    (solve : ∀ w : List Turn, validWordKey w ∈ other → SolvedBy 20 (eval action w))
    (complete : 55882119 ≤ other.card) : OuterDiameterLE 20 := by
  have chosen : other ⊆ keysBeyondAGPrefix :=
    fun _ mem => (Finset.mem_sdiff.mp (subset mem)).1
  have separate : Disjoint amPrefixCanonicalKeys other := by
    rw [Finset.disjoint_left]
    exact fun _ known mem => (Finset.mem_sdiff.mp (subset mem)).2 known
  apply diameter_twenty_of_remaining_after_AG_prefix ball first family ahag ag
    (Finset.union_subset amPrefixCanonicalKeys_subset_remaining chosen)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (amPrefixCanonicalKeys_solved am w) (solve w)
  · calc
      55882214 ≤ 95 + other.card := by omega
      _ = amPrefixCanonicalKeys.card + other.card :=
        congrArg (fun n => n + other.card) amPrefixCanonicalKeys_card.symm
      _ = (amPrefixCanonicalKeys ∪ other).card := (Finset.card_union_of_disjoint separate).symm

end Rubik.Cube.Odd.HTM.KernelCover
