module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelCosetExtension
public import Rubik.OddHTMKernelAPrefixRows
import Mathlib.Tactic

/-! Extending the AM coset by two turns supplies ninety-five additional canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

def amPrefix : List (Fin 18) := aPrefix ++ [12]

structure AMPrefixCanonicalEntry where
  first : Fin 18
  last : Fin 18
  axis : Fin 16
  word : List (Fin 18)
  address : Nat

def amPrefixCanonicalEntry (i : Fin 95) : AMPrefixCanonicalEntry :=
  (#v[
    ⟨2, 4, 3, [5, 17, 3, 1], 4485565⟩,
    ⟨2, 10, 8, [3, 14, 5, 10], 4501080⟩,
    ⟨2, 9, 4, [17, 0, 15, 9], 5329992⟩,
    ⟨0, 4, 3, [5, 17, 5, 1], 5601663⟩,
    ⟨0, 9, 4, [17, 0, 17, 9], 6448275⟩,
    ⟨0, 10, 8, [3, 14, 3, 10], 6736176⟩,
    ⟨0, 13, 1, [0, 17, 0, 16], 13448136⟩,
    ⟨2, 6, 3, [5, 17, 3, 6], 13459051⟩,
    ⟨2, 7, 3, [5, 17, 3, 7], 13463451⟩,
    ⟨0, 12, 9, [3, 15, 3, 15], 13511712⟩,
    ⟨2, 11, 10, [14, 2, 12, 9], 14093250⟩,
    ⟨0, 16, 3, [5, 17, 5, 13], 14559132⟩,
    ⟨0, 6, 3, [5, 17, 5, 6], 14562019⟩,
    ⟨0, 8, 3, [5, 17, 5, 8], 14566419⟩,
    ⟨0, 7, 3, [5, 17, 5, 7], 14575149⟩,
    ⟨2, 12, 9, [3, 15, 5, 15], 14626821⟩,
    ⟨2, 13, 1, [0, 17, 2, 16], 15678850⟩,
    ⟨0, 11, 10, [14, 2, 14, 9], 16315188⟩,
    ⟨16, 2, 12, [15, 3, 1, 17], 41578967⟩,
    ⟨10, 2, 0, [0, 12, 10, 2], 41738391⟩,
    ⟨11, 0, 2, [12, 5, 11, 12], 49868407⟩,
    ⟨10, 0, 10, [14, 2, 10, 14], 54947256⟩,
    ⟨11, 2, 2, [12, 5, 11, 14], 58844566⟩,
    ⟨7, 4, 11, [2, 15, 7, 4], 142506774⟩,
    ⟨10, 1, 0, [0, 12, 10, 1], 142507062⟩,
    ⟨7, 5, 11, [2, 15, 7, 3], 151502617⟩,
    ⟨6, 15, 4, [17, 0, 6, 3], 151697452⟩,
    ⟨1, 12, 4, [17, 0, 16, 0], 340446113⟩,
    ⟨8, 2, 11, [2, 15, 6, 0], 340697635⟩,
    ⟨1, 14, 14, [15, 2, 16, 0], 353883202⟩,
    ⟨8, 0, 3, [5, 17, 8, 5], 355005944⟩,
    ⟨16, 0, 12, [15, 3, 1, 15], 360144034⟩,
    ⟨6, 12, 14, [15, 2, 9, 2], 368117434⟩,
    ⟨7, 2, 2, [12, 5, 7, 14], 368457136⟩,
    ⟨6, 14, 8, [3, 14, 8, 12], 377395387⟩,
    ⟨7, 0, 2, [12, 5, 7, 12], 377398285⟩,
    ⟨16, 1, 12, [15, 3, 1, 16], 386527755⟩,
    ⟨7, 10, 10, [14, 2, 7, 10], 386667781⟩,
    ⟨4, 13, 6, [17, 5, 13, 4], 386737710⟩,
    ⟨6, 9, 8, [3, 14, 8, 11], 390274144⟩,
    ⟨16, 3, 12, [15, 3, 1, 12], 390830104⟩,
    ⟨16, 5, 12, [15, 3, 1, 14], 390847609⟩,
    ⟨16, 4, 12, [15, 3, 1, 13], 391110841⟩,
    ⟨1, 16, 12, [15, 3, 16, 1], 391216600⟩,
    ⟨8, 11, 11, [2, 15, 6, 9], 394998064⟩,
    ⟨4, 16, 12, [15, 3, 13, 1], 395379583⟩,
    ⟨1, 4, 12, [15, 3, 16, 13], 395624389⟩,
    ⟨1, 8, 3, [5, 17, 4, 8], 399796352⟩,
    ⟨1, 13, 6, [17, 5, 16, 4], 399859279⟩,
    ⟨10, 3, 13, [2, 14, 7, 5], 451473270⟩,
    ⟨10, 4, 13, [2, 14, 7, 4], 460286072⟩,
    ⟨7, 1, 1, [0, 17, 10, 1], 460286797⟩,
    ⟨15, 3, 12, [15, 3, 0, 12], 469308958⟩,
    ⟨1, 15, 4, [17, 0, 16, 3], 469638196⟩,
    ⟨5, 8, 11, [2, 15, 3, 6], 469653487⟩,
    ⟨7, 14, 2, [12, 5, 7, 3], 470442705⟩,
    ⟨7, 12, 2, [12, 5, 7, 5], 479294369⟩,
    ⟨6, 11, 0, [0, 12, 6, 11], 515164732⟩,
    ⟨4, 7, 2, [12, 5, 16, 7], 516422401⟩,
    ⟨16, 10, 4, [17, 0, 4, 10], 516562485⟩,
    ⟨6, 17, 8, [3, 14, 8, 15], 516802461⟩,
    ⟨7, 3, 2, [12, 5, 7, 15], 516912549⟩,
    ⟨1, 6, 8, [3, 14, 4, 8], 520829050⟩,
    ⟨1, 7, 2, [12, 5, 13, 7], 521005481⟩,
    ⟨8, 10, 11, [2, 15, 6, 10], 525447268⟩,
    ⟨1, 10, 4, [17, 0, 16, 10], 525484457⟩,
    ⟨10, 13, 4, [17, 0, 10, 1], 527751133⟩,
    ⟨8, 9, 3, [5, 17, 8, 9], 528671644⟩,
    ⟨6, 1, 9, [3, 15, 9, 4], 529679113⟩,
    ⟨6, 4, 8, [3, 14, 8, 1], 529681300⟩,
    ⟨4, 6, 8, [3, 14, 1, 8], 529681822⟩,
    ⟨10, 5, 4, [17, 0, 10, 12], 529735957⟩,
    ⟨16, 7, 2, [12, 5, 1, 7], 529824453⟩,
    ⟨4, 10, 4, [17, 0, 13, 10], 529859329⟩,
    ⟨7, 13, 6, [17, 5, 10, 4], 532055149⟩,
    ⟨15, 6, 8, [3, 14, 17, 8], 534134383⟩,
    ⟨5, 16, 12, [15, 3, 14, 1], 534175603⟩,
    ⟨1, 5, 12, [15, 3, 16, 14], 534210889⟩,
    ⟨5, 10, 4, [17, 0, 12, 10], 534216040⟩,
    ⟨3, 13, 6, [17, 5, 14, 4], 534281506⟩,
    ⟨5, 7, 2, [12, 5, 17, 7], 534286024⟩,
    ⟨5, 17, 12, [15, 3, 14, 2], 536773999⟩,
    ⟨5, 15, 12, [15, 3, 14, 0], 536774002⟩,
    ⟨5, 6, 0, [0, 12, 5, 6], 563506693⟩,
    ⟨7, 15, 2, [12, 5, 7, 2], 563696692⟩,
    ⟨1, 17, 4, [17, 0, 16, 5], 902982698⟩,
    ⟨17, 3, 4, [17, 0, 5, 14], 903771170⟩,
    ⟨3, 10, 13, [2, 14, 5, 7], 908372512⟩,
    ⟨3, 7, 9, [3, 15, 0, 10], 908617456⟩,
    ⟨3, 15, 9, [3, 15, 0, 12], 908774938⟩,
    ⟨3, 17, 9, [3, 15, 0, 14], 908774947⟩,
    ⟨1, 3, 9, [3, 15, 4, 0], 909071624⟩,
    ⟨5, 13, 3, [5, 17, 0, 16], 909142397⟩,
    ⟨3, 16, 9, [3, 15, 0, 13], 909176626⟩,
    ⟨7, 17, 9, [3, 15, 10, 14], 938509324⟩
  ] : Vector AMPrefixCanonicalEntry 95)[i.val]

def amPrefixCanonicalKey (i : Fin 95) : ValidJobKey :=
  validWordKey ((amPrefixCanonicalEntry i).word.map turnAt)

theorem amPrefixCanonicalKey_mem (i : Fin 95) : amPrefixCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (amPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem amPrefixCanonicalKey_rank (i : Fin 95) :
    (amPrefixCanonicalKey i).rank.val = (amPrefixCanonicalEntry i).address :=
  rank_of_checked_address (w := (amPrefixCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

def amPrefixCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image amPrefixCanonicalKey

theorem mem_amPrefixCanonicalKeys (k : ValidJobKey) :
    k ∈ amPrefixCanonicalKeys ↔ ∃ i, amPrefixCanonicalKey i = k := by
  simp [amPrefixCanonicalKeys]

theorem amPrefixCanonicalKeys_subset : amPrefixCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_amPrefixCanonicalKeys k).mp hk
  exact amPrefixCanonicalKey_mem i

theorem amPrefixCanonicalKeys_card : amPrefixCanonicalKeys.card = 95 := by
  have addresses : ∀ i j : Fin 95, (amPrefixCanonicalEntry i).address =
      (amPrefixCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective amPrefixCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← amPrefixCanonicalKey_rank i, ← amPrefixCanonicalKey_rank j, eq]
  rw [amPrefixCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem amPrefixCanonicalKeys_solved
    (cover : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action (amPrefix.map turnAt)) → SolvedBy 18 g)
    (w : List Turn) (mem : validWordKey w ∈ amPrefixCanonicalKeys) :
    SolvedBy 20 (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_amPrefixCanonicalKeys (validWordKey w)).mp mem
  let entry := amPrefixCanonicalEntry i
  let suffix := [entry.first, entry.last]
  have extended : ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action ((amPrefix ++ suffix).map turnAt)) → SolvedBy 20 g := by
    intro g reachable phase
    rw [List.map_append] at phase
    exact solvedBy_of_coset_extension cover reachable phase
  exact solve_of_axial_record (axis := entry.axis) (by fin_cases i <;> decide +kernel) extended w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
