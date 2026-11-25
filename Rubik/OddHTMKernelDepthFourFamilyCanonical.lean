module

public import Rubik.OddHTMKernelDepthFourCanonical
public import Rubik.OddHTMKernelDepthFourSharedRows
import Mathlib.Tactic

/-! Four distinct deeper canonical cosets use the same depth-four row certificate. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

structure DepthFourADMCanonicalEntry where
  lastTurn : Fin 18
  axis : Fin 16
  word : List (Fin 18)
  address : Nat

def depthFourADMCanonicalEntry (i : Fin 4) : DepthFourADMCanonicalEntry :=
  (#v[
    ⟨0, 2, [12, 15, 5, 12], 354998626⟩,
    ⟨1, 5, [5, 2, 12, 4], 1410000359⟩,
    ⟨6, 12, [15, 12, 3, 8], 1430091437⟩,
    ⟨7, 0, [0, 3, 12, 7], 1409880074⟩
  ] : Vector DepthFourADMCanonicalEntry 4)[i.val]

def depthFourADMCanonicalKey (i : Fin 4) : ValidJobKey :=
  validWordKey ((depthFourADMCanonicalEntry i).word.map turnAt)

theorem depthFourADMCanonicalKey_mem (i : Fin 4) :
    depthFourADMCanonicalKey i ∈ canonicalJobs :=
  canonical_of_record (w := (depthFourADMCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFourADMCanonicalKey_rank (i : Fin 4) :
    (depthFourADMCanonicalKey i).rank.val = (depthFourADMCanonicalEntry i).address :=
  rank_of_checked_address (w := (depthFourADMCanonicalEntry i).word) (by fin_cases i <;> decide +kernel)

theorem depthFourADMCanonicalKey_solved {budget : Nat} (i : Fin 4)
    (cover : ∀ g ∈ cubeGroup, phaseOne g =
      phaseOne (depthFourPosition (depthFourADMWord (depthFourADMCanonicalEntry i).lastTurn)) → SolvedBy budget g)
    (w : List Turn) (eq : validWordKey w = depthFourADMCanonicalKey i) :
    SolvedBy budget (eval action w) :=
  solve_of_axial_record (axis := (depthFourADMCanonicalEntry i).axis)
    (by fin_cases i <;> decide +kernel) cover w eq

def depthFourADMCanonicalKeys : Finset ValidJobKey :=
  Finset.univ.image depthFourADMCanonicalKey

theorem mem_depthFourADMCanonicalKeys (k : ValidJobKey) :
    k ∈ depthFourADMCanonicalKeys ↔ ∃ i, depthFourADMCanonicalKey i = k := by
  simp [depthFourADMCanonicalKeys]

theorem depthFourADMCanonicalKeys_subset : depthFourADMCanonicalKeys ⊆ canonicalJobs := by
  intro k hk
  obtain ⟨i, rfl⟩ := (mem_depthFourADMCanonicalKeys k).mp hk
  exact depthFourADMCanonicalKey_mem i

theorem depthFourADMCanonicalKeys_card : depthFourADMCanonicalKeys.card = 4 := by
  have addresses : ∀ i j : Fin 4, (depthFourADMCanonicalEntry i).address =
      (depthFourADMCanonicalEntry j).address → i = j := by
    decide +kernel
  have injective : Function.Injective depthFourADMCanonicalKey := by
    intro i j eq
    apply addresses
    rw [← depthFourADMCanonicalKey_rank i, ← depthFourADMCanonicalKey_rank j, eq]
  rw [depthFourADMCanonicalKeys, Finset.card_image_of_injective _ injective]
  simp

theorem depthFourADMCanonicalKeys_solved {budget : Nat}
    (covers : ∀ last g, g ∈ cubeGroup → phaseOne g = phaseOne (depthFourPosition (depthFourADMWord last)) →
      SolvedBy budget g)
    (w : List Turn) (mem : validWordKey w ∈ depthFourADMCanonicalKeys) :
    SolvedBy budget (eval action w) := by
  obtain ⟨i, eq⟩ := (mem_depthFourADMCanonicalKeys (validWordKey w)).mp mem
  exact depthFourADMCanonicalKey_solved i (covers _) w eq.symm

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
