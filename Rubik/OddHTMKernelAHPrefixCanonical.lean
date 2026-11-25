module

public import Rubik.OddHTMKernelAMPrefixCanonical
import Mathlib.Tactic

/-! Extending the AH coset by two turns supplies twenty-one additional canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def ahPrefix : List (Fin 18) := aPrefix ++ [7]

def ahPrefixCanonicalEntry (i : Fin 21) : AMPrefixCanonicalEntry :=
  (#v[
    ⟨14, 2, 15, [14, 10, 5, 12], 50429656⟩,
    ⟨14, 0, 15, [14, 10, 5, 14], 59404402⟩,
    ⟨1, 6, 7, [12, 10, 13, 11], 111976425⟩,
    ⟨12, 4, 11, [2, 7, 15, 4], 142490676⟩,
    ⟨14, 1, 1, [0, 10, 15, 1], 151239773⟩,
    ⟨1, 14, 1, [0, 10, 1, 15], 151449673⟩,
    ⟨12, 5, 11, [2, 7, 15, 3], 151487274⟩,
    ⟨12, 2, 2, [12, 7, 5, 14], 368452817⟩,
    ⟨12, 0, 2, [12, 7, 5, 12], 377393282⟩,
    ⟨12, 10, 10, [14, 7, 2, 10], 386671432⟩,
    ⟨10, 12, 2, [12, 7, 10, 5], 390971141⟩,
    ⟨14, 10, 15, [14, 10, 5, 7], 390975448⟩,
    ⟨14, 7, 14, [15, 10, 0, 10], 395629384⟩,
    ⟨12, 6, 3, [5, 7, 17, 6], 399897269⟩,
    ⟨12, 7, 12, [15, 7, 3, 7], 399933400⟩,
    ⟨14, 4, 11, [2, 7, 17, 4], 452097705⟩,
    ⟨12, 1, 1, [0, 10, 17, 1], 460846802⟩,
    ⟨1, 12, 1, [0, 10, 1, 17], 461056382⟩,
    ⟨14, 5, 11, [2, 7, 17, 3], 461094303⟩,
    ⟨12, 3, 2, [12, 7, 5, 15], 516907761⟩,
    ⟨14, 3, 6, [17, 10, 3, 14], 525216977⟩
  ] : Vector AMPrefixCanonicalEntry 21)[i.val]

def ahPrefixCanonicalKey (i : Fin 21) : ValidJobKey :=
  validWordKey ((ahPrefixCanonicalEntry i).word.map turnAt)

theorem ahPrefixCanonicalKey_mem (i : Fin 21) : ahPrefixCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (ahPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem ahPrefixCanonicalKey_rank (i : Fin 21) :
    (ahPrefixCanonicalKey i).rank.val = (ahPrefixCanonicalEntry i).address :=
  rank_of_checked_address (w := (ahPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

def ahPrefixCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image ahPrefixCanonicalKey

theorem mem_ahPrefixCanonicalKeys (k : ValidJobKey) :
    k ∈ ahPrefixCanonicalKeys ↔ ∃ i, ahPrefixCanonicalKey i = k := by
  simp [ahPrefixCanonicalKeys]

theorem ahPrefixCanonicalKeys_subset : ahPrefixCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_ahPrefixCanonicalKeys k).mp hk
  exact ahPrefixCanonicalKey_mem i

theorem ahPrefixCanonicalKeys_card : ahPrefixCanonicalKeys.card = 21 := by
  have addresses : ∀ i j : Fin 21, (ahPrefixCanonicalEntry i).address =
      (ahPrefixCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective ahPrefixCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← ahPrefixCanonicalKey_rank i, ← ahPrefixCanonicalKey_rank j, eq]
  rw [ahPrefixCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem ahPrefixCanonicalKeys_solved
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (ahPrefix.map turnAt)) → SolvedBy 18 g)
    (w : List Turn) (mem : validWordKey w ∈ ahPrefixCanonicalKeys) :
    SolvedBy 20 (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_ahPrefixCanonicalKeys (validWordKey w)).mp mem
  let entry := ahPrefixCanonicalEntry i
  let suffix := [entry.first, entry.last]
  have extended : ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action ((ahPrefix ++ suffix).map turnAt)) → SolvedBy 20 g := by
    intro g reachable phase
    rw [List.map_append] at phase
    exact solvedBy_of_coset_extension cover reachable phase
  exact solve_of_axial_record (axis := entry.axis) (by fin_cases i <;> decide +kernel) extended w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
