module

public import Rubik.OddHTMKernelCanonicalCensus
public import Rubik.OddHTMKernelShortHintsChecked
import Mathlib.Tactic

/-! Combine the short coset certificates with a cover of the deeper canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

/-- A solved selected coset certifies the canonical key in its axial orbit. -/
theorem exists_solved_canonical_of_selected {budget : Nat} (base : List Turn)
    (selectedBase : selected (jobKey base).1 = true)
    (solve : ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action base) → SolvedBy budget g) :
    ∃ key ∈ canonicalJobs, ∀ w : List Turn, validWordKey w = key → SolvedBy budget (eval action w) := by
  obtain ⟨s, hs, v, hv, chosen, minimal⟩ := exists_selected_job_minimum selected packedJobAddress base selectedBase
  refine ⟨validWordKey v, ?_, ?_⟩
  · rw [mem_canonicalJobs, validWordKey_unpack]
    exact ⟨chosen, minimal⟩
  · intro w hw
    have same : jobKey w = jobKey v := by simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack hw
    have hi := axialSymmetries_inv hs
    have hsym : s ∈ symmetries := List.mem_of_mem_filter hs
    obtain ⟨u, _, hu⟩ := word_conjugate hsym w
    have baseEq : eval action base = s⁻¹⁻¹ * eval action v * s⁻¹ := by rw [hv]; group
    have keyOf (a b : List Turn) (he : eval action b = s⁻¹⁻¹ * eval action a * s⁻¹) :
        axialJobKey s⁻¹ (jobKey a).1 (jobKey a).2 = jobKey b :=
      axialJobKey_word s⁻¹ hi a b
        (congrArg EdgePattern.coverKey (reorientEdgePattern_word _ (List.mem_of_mem_filter hi) a b he)) he
    have hu' : eval action u = s⁻¹⁻¹ * eval action w * s⁻¹ := by simpa only [inv_inv] using hu
    have key : jobKey u = jobKey base := by rw [← keyOf w u hu', same, keyOf v base baseEq]
    have solved := solve (eval action u) (word_mem_cubeGroup u) (phaseOne_of_jobKey_eq key)
    have h := solvedBy_conjugate (symmetries_inv hsym) solved
    rwa [hu, show s⁻¹ * (s * eval action w * s⁻¹) * s⁻¹⁻¹ = eval action w by group] at h

/-- Only canonical cosets without an entry of at most three turns need more certificates. -/
theorem diameter_twenty_of_remaining_canonical (ball : Phase17BallSound)
    (remaining : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 3 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w)) : OuterDiameterLE 20 := by
  apply diameter_of_selected_canonical packedJobAddress
  intro w selected canonical
  by_cases short : ∃ entry : List Turn, entry.length ≤ 3 ∧ eval action entry * eval action w ∈ phaseStabilizer
  · obtain ⟨entry, length, enters⟩ := short
    exact solvedBy_twenty_of_three_turn_entry ball w entry length enters
  · exact remaining w ⟨selected, canonical⟩ fun entry length enters => short ⟨entry, length, enters⟩

end Rubik.Cube.Odd.HTM.KernelCover
