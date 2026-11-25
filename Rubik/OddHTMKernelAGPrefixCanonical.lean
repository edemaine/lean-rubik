module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetExtension
public import Rubik.OddHTMKernelAGPrefixPoints
import Mathlib.Tactic

/-! Extending the AG coset by two turns supplies forty-eight additional canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

structure AGPrefixCanonicalEntry where
  first : Fin 18
  last : Fin 18
  axis : Fin 16
  word : List (Fin 18)
  address : Nat

def agPrefixCanonicalEntry (i : Fin 48) : AGPrefixCanonicalEntry :=
  (#v[
    ⟨2, 6, 15, [14, 9, 12, 9], 4479678⟩,
    ⟨0, 6, 7, [12, 11, 12, 11], 4479975⟩,
    ⟨15, 0, 0, [0, 6, 15, 0], 4804845⟩,
    ⟨0, 4, 13, [2, 9, 2, 4], 5318856⟩,
    ⟨0, 10, 13, [2, 9, 2, 7], 5318948⟩,
    ⟨0, 9, 13, [2, 9, 2, 6], 5318952⟩,
    ⟨0, 11, 13, [2, 9, 2, 8], 5318964⟩,
    ⟨0, 13, 5, [5, 11, 5, 13], 5319054⟩,
    ⟨2, 7, 1, [0, 11, 2, 10], 5319135⟩,
    ⟨2, 4, 13, [2, 9, 0, 4], 14067294⟩,
    ⟨2, 9, 13, [2, 9, 0, 6], 14067434⟩,
    ⟨2, 10, 13, [2, 9, 0, 7], 14067450⟩,
    ⟨2, 11, 13, [2, 9, 0, 8], 14067486⟩,
    ⟨0, 7, 1, [0, 11, 0, 10], 14067759⟩,
    ⟨15, 2, 0, [0, 6, 15, 2], 15783582⟩,
    ⟨17, 0, 5, [5, 11, 17, 5], 53891661⟩,
    ⟨14, 0, 7, [12, 11, 2, 12], 118789728⟩,
    ⟨11, 13, 14, [15, 9, 8, 1], 120934377⟩,
    ⟨14, 2, 15, [14, 9, 5, 12], 122093542⟩,
    ⟨9, 1, 0, [0, 6, 9, 1], 336835369⟩,
    ⟨4, 9, 13, [2, 9, 4, 6], 336835483⟩,
    ⟨9, 0, 13, [2, 9, 6, 2], 336835642⟩,
    ⟨9, 4, 0, [0, 6, 9, 4], 336836175⟩,
    ⟨13, 9, 8, [3, 8, 13, 11], 341279467⟩,
    ⟨9, 13, 5, [5, 11, 8, 13], 341279575⟩,
    ⟨17, 2, 14, [15, 9, 3, 17], 377501902⟩,
    ⟨17, 3, 8, [3, 8, 15, 0], 452352303⟩,
    ⟨12, 0, 8, [3, 8, 14, 3], 471572088⟩,
    ⟨4, 11, 1, [0, 11, 4, 6], 475123579⟩,
    ⟨11, 0, 0, [0, 6, 11, 0], 475124566⟩,
    ⟨12, 2, 8, [3, 8, 14, 5], 479309694⟩,
    ⟨13, 11, 8, [3, 8, 13, 9], 479568337⟩,
    ⟨5, 15, 10, [14, 8, 15, 5], 498465843⟩,
    ⟨3, 15, 10, [14, 8, 17, 5], 498466569⟩,
    ⟨14, 8, 14, [15, 9, 0, 11], 506484121⟩,
    ⟨3, 17, 10, [14, 8, 17, 3], 507423793⟩,
    ⟨5, 17, 10, [14, 8, 15, 3], 507423795⟩,
    ⟨17, 5, 14, [15, 9, 3, 14], 516259590⟩,
    ⟨15, 3, 10, [14, 8, 5, 17], 534266305⟩,
    ⟨15, 5, 10, [14, 8, 5, 15], 534823990⟩,
    ⟨14, 3, 6, [17, 11, 3, 14], 561050648⟩,
    ⟨12, 5, 0, [0, 6, 12, 5], 563502418⟩,
    ⟨3, 12, 0, [0, 6, 3, 12], 908242064⟩,
    ⟨3, 14, 0, [0, 6, 3, 14], 908243459⟩,
    ⟨5, 14, 0, [0, 6, 5, 14], 908243594⟩,
    ⟨5, 12, 0, [0, 6, 5, 12], 908243603⟩,
    ⟨12, 3, 6, [17, 11, 5, 14], 937284767⟩,
    ⟨14, 5, 12, [15, 8, 5, 14], 1429971062⟩
  ] : Vector AGPrefixCanonicalEntry 48)[i.val]

def agPrefixCanonicalKey (i : Fin 48) : ValidJobKey :=
  validWordKey ((agPrefixCanonicalEntry i).word.map turnAt)

theorem agPrefixCanonicalKey_mem (i : Fin 48) : agPrefixCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (agPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem agPrefixCanonicalKey_rank (i : Fin 48) :
    (agPrefixCanonicalKey i).rank.val = (agPrefixCanonicalEntry i).address :=
  rank_of_checked_address (w := (agPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

def agPrefixCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image agPrefixCanonicalKey

theorem mem_agPrefixCanonicalKeys (k : ValidJobKey) :
    k ∈ agPrefixCanonicalKeys ↔ ∃ i, agPrefixCanonicalKey i = k := by
  simp [agPrefixCanonicalKeys]

theorem agPrefixCanonicalKeys_subset : agPrefixCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_agPrefixCanonicalKeys k).mp hk
  exact agPrefixCanonicalKey_mem i

theorem agPrefixCanonicalKeys_card : agPrefixCanonicalKeys.card = 48 := by
  have addresses : ∀ i j : Fin 48, (agPrefixCanonicalEntry i).address =
      (agPrefixCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective agPrefixCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← agPrefixCanonicalKey_rank i, ← agPrefixCanonicalKey_rank j, eq]
  rw [agPrefixCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem agPrefixCanonicalKeys_solved
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (agPrefix.map turnAt)) → SolvedBy 18 g)
    (w : List Turn) (mem : validWordKey w ∈ agPrefixCanonicalKeys) :
    SolvedBy 20 (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_agPrefixCanonicalKeys (validWordKey w)).mp mem
  let entry := agPrefixCanonicalEntry i
  let suffix := [entry.first, entry.last]
  have extended : ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action ((agPrefix ++ suffix).map turnAt)) → SolvedBy 20 g := by
    intro g reachable phase
    rw [List.map_append] at phase
    exact solvedBy_of_coset_extension cover reachable phase
  exact solve_of_axial_record (axis := entry.axis) (by fin_cases i <;> decide +kernel) extended w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
