module

public import Rubik.OddHTMKernelAMPrefixCanonical
import Mathlib.Tactic

/-! Extending the AN coset by two turns supplies five additional canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def anPrefix : List (Fin 18) := aPrefix ++ [13]

def anPrefixCanonicalEntry (i : Fin 5) : AMPrefixCanonicalEntry :=
  (#v[
    ⟨6, 9, 5, [5, 13, 11, 8], 341280159⟩,
    ⟨6, 11, 1, [0, 16, 11, 6], 479568543⟩,
    ⟨7, 14, 2, [12, 4, 7, 3], 520861879⟩,
    ⟨7, 12, 6, [17, 4, 10, 5], 529820053⟩,
    ⟨1, 15, 4, [17, 1, 16, 3], 879180200⟩
  ] : Vector AMPrefixCanonicalEntry 5)[i.val]

def anPrefixCanonicalKey (i : Fin 5) : ValidJobKey :=
  validWordKey ((anPrefixCanonicalEntry i).word.map turnAt)

theorem anPrefixCanonicalKey_mem (i : Fin 5) : anPrefixCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (anPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem anPrefixCanonicalKey_rank (i : Fin 5) :
    (anPrefixCanonicalKey i).rank.val = (anPrefixCanonicalEntry i).address :=
  rank_of_checked_address (w := (anPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

def anPrefixCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image anPrefixCanonicalKey

theorem mem_anPrefixCanonicalKeys (k : ValidJobKey) :
    k ∈ anPrefixCanonicalKeys ↔ ∃ i, anPrefixCanonicalKey i = k := by
  simp [anPrefixCanonicalKeys]

theorem anPrefixCanonicalKeys_subset : anPrefixCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_anPrefixCanonicalKeys k).mp hk
  exact anPrefixCanonicalKey_mem i

theorem anPrefixCanonicalKeys_card : anPrefixCanonicalKeys.card = 5 := by
  have addresses : ∀ i j : Fin 5, (anPrefixCanonicalEntry i).address =
      (anPrefixCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective anPrefixCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← anPrefixCanonicalKey_rank i, ← anPrefixCanonicalKey_rank j, eq]
  rw [anPrefixCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem anPrefixCanonicalKeys_solved
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (anPrefix.map turnAt)) → SolvedBy 18 g)
    (w : List Turn) (mem : validWordKey w ∈ anPrefixCanonicalKeys) :
    SolvedBy 20 (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_anPrefixCanonicalKeys (validWordKey w)).mp mem
  let entry := anPrefixCanonicalEntry i
  let suffix := [entry.first, entry.last]
  have extended : ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action ((anPrefix ++ suffix).map turnAt)) → SolvedBy 20 g := by
    intro g reachable phase
    rw [List.map_append] at phase
    exact solvedBy_of_coset_extension cover reachable phase
  exact solve_of_axial_record (axis := entry.axis) (by fin_cases i <;> decide +kernel) extended w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
