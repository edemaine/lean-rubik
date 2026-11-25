module

public import Rubik.OddHTMKernelCanonicalCover
public import Rubik.OddHTMPackedJobIndex
import Mathlib.Tactic

/-! A finite roster for the kernel-checked selection of cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

def IsCanonical (k : CoverKey × TwistKey) : Prop :=
  selected k.1 = true ∧
    ∀ s ∈ axialSymmetries, selected (axialJobKey s k.1 k.2).1 = true →
      packedJobAddress k ≤ packedJobAddress (axialJobKey s k.1 k.2)

noncomputable def canonicalJobs : Finset ValidJobKey := by
  classical
  exact Finset.univ.filter fun k => IsCanonical k.unpack

theorem mem_canonicalJobs (k : ValidJobKey) : k ∈ canonicalJobs ↔ IsCanonical k.unpack := by
  classical
  simp [canonicalJobs]

def validWordKey (w : List Turn) : ValidJobKey :=
  decodeReachableKey ⟨phaseOne (eval action w), ⟨eval action w, word_mem_cubeGroup w⟩, rfl⟩

@[simp]
theorem validWordKey_unpack (w : List Turn) : (validWordKey w).unpack = jobKey w := by
  simp only [validWordKey, decodeReachableKey, ValidJobKey.unpack, decodeJobKey_word, Prod.eta]

/-- A roster whose entries are certified and whose cardinality reaches that
of the canonical domain proves the diameter bound. -/
theorem diameter_of_canonical_job_count {budget : Nat} (solved : Finset ValidJobKey)
    (subset : solved ⊆ canonicalJobs)
    (certify : ∀ w : List Turn, validWordKey w ∈ solved → SolvedBy budget (eval action w))
    (count : canonicalJobs.card ≤ solved.card) : OuterDiameterLE budget := by
  have complete := Finset.eq_of_subset_of_card_le subset count
  apply diameter_of_selected_canonical packedJobAddress
  intro w chosen canonical
  apply certify w
  rw [complete, mem_canonicalJobs, validWordKey_unpack]
  exact ⟨chosen, canonical⟩

end Rubik.Cube.Odd.HTM.KernelCover
