module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelDepthFourAHAG
import Mathlib.Tactic

/-! Ten distinct deeper canonical cosets use the same depth-four row certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

structure DepthFourAHAGCanonicalEntry where
  axis : Fin 16
  word : List (Fin 18)
  address : Nat

def depthFourAHAGCanonicalEntry (i : Fin 10) : DepthFourAHAGCanonicalEntry :=
  (#v[
    ⟨1, [0, 10, 0, 11], 14067192⟩,
    ⟨13, [2, 10, 2, 11], 5319972⟩,
    ⟨7, [12, 10, 12, 8], 4479390⟩,
    ⟨7, [12, 10, 12, 7], 4479382⟩,
    ⟨7, [12, 10, 12, 6], 4479384⟩,
    ⟨7, [12, 10, 12, 4], 4479264⟩,
    ⟨2, [12, 7, 15, 5], 534299030⟩,
    ⟨11, [2, 7, 5, 17], 909098332⟩,
    ⟨2, [12, 7, 15, 2], 499765494⟩,
    ⟨2, [12, 7, 15, 0], 499765497⟩
  ] : Vector DepthFourAHAGCanonicalEntry 10)[i.val]

def depthFourAHAGCanonicalKey (i : Fin 10) : ValidJobKey :=
  validWordKey ((depthFourAHAGCanonicalEntry i).word.map turnAt)

theorem depthFourAHAGCanonicalKey_mem (i : Fin 10) :
    depthFourAHAGCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (depthFourAHAGCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFourAHAGCanonicalKey_rank (i : Fin 10) :
    (depthFourAHAGCanonicalKey i).rank.val = (depthFourAHAGCanonicalEntry i).address :=
  rank_of_checked_address (w := (depthFourAHAGCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFourAHAGCanonicalKey_solved {budget : Nat} (i : Fin 10)
    (cover : ∀ g ∈ cubeGroup, phaseOne g =
      phaseOne (depthFourPosition (depthFourAHAGCase i).base) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFourAHAGCanonicalKey i) :
    SolvedBy budget (eval action w) :=
  solve_of_axial_record (axis := (depthFourAHAGCanonicalEntry i).axis)
    (by fin_cases i <;> decide +kernel) cover w eq

def depthFourAHAGCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image depthFourAHAGCanonicalKey

theorem mem_depthFourAHAGCanonicalKeys (k : ValidJobKey) :
    k ∈ depthFourAHAGCanonicalKeys ↔ ∃ i, depthFourAHAGCanonicalKey i = k := by
  simp [depthFourAHAGCanonicalKeys]

theorem depthFourAHAGCanonicalKeys_subset : depthFourAHAGCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_depthFourAHAGCanonicalKeys k).mp hk
  exact depthFourAHAGCanonicalKey_mem i

theorem depthFourAHAGCanonicalKeys_card : depthFourAHAGCanonicalKeys.card = 10 := by
  have addresses : ∀ i j : Fin 10, (depthFourAHAGCanonicalEntry i).address =
      (depthFourAHAGCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective depthFourAHAGCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← depthFourAHAGCanonicalKey_rank i, ← depthFourAHAGCanonicalKey_rank j, eq]
  rw [depthFourAHAGCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem depthFourAHAGCanonicalKeys_solved {budget : Nat}
    (covers : ∀ i g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base) →
      SolvedBy budget g)
    (w : List Turn) (mem : validWordKey w ∈ depthFourAHAGCanonicalKeys) :
    SolvedBy budget (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_depthFourAHAGCanonicalKeys (validWordKey w)).mp mem
  exact depthFourAHAGCanonicalKey_solved i (covers _) w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
