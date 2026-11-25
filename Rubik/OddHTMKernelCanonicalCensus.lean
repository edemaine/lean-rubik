module

public import Rubik.OddHTMKernelCensusPartA
public import Rubik.OddHTMKernelCensusPartB
public import Rubik.OddHTMKernelCensusPartC
public import Rubik.OddHTMKernelCensusPartD
import Mathlib.Tactic

/-! The exact number of canonical positions in the selected phase-one cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

private theorem census_checked (i : Fin 16) : checkCensus i = true := by
  fin_cases i
  · exact census0_checked
  · exact census1_checked
  · exact census2_checked
  · exact census3_checked
  · exact census4_checked
  · exact census5_checked
  · exact census6_checked
  · exact census7_checked
  · exact census8_checked
  · exact census9_checked
  · exact census10_checked
  · exact census11_checked
  · exact census12_checked
  · exact census13_checked
  · exact census14_checked
  · exact census15_checked

private theorem census_weighted : (∑ i : Fin 16, edgeCensus[i.val] * twistCensus[i.val]) = 55882296 * 16 := by
  decide +kernel

/-- The selected canonical cover contains exactly 55,882,296 phase-one keys. -/
theorem canonicalJobs_card : canonicalJobs.card = 55882296 := by
  have quotient := canonicalJobs_card_eq_counted
  have hcount (i : Fin 16) : countedEdgesFor i = edgeCensus[i.val] ∧ countedTwistsFor i = twistCensus[i.val] := by
    simpa only [checkCensus, Bool.and_eq_true, beq_iff_eq] using census_checked i
  have he : (∑ i : Fin 16, countedEdgesFor i * countedTwistsFor i) =
      ∑ i : Fin 16, edgeCensus[i.val] * twistCensus[i.val] := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hcount i).1, (hcount i).2]
  rw [he, census_weighted] at quotient
  omega

/-- Solutions for the counted canonical cosets suffice for the diameter bound. -/
theorem diameter_of_counted_canonical_jobs {budget : Nat} (solved : Finset ValidJobKey)
    (chosen : solved ⊆ canonicalJobs)
    (certify : ∀ w : List Turn, validWordKey w ∈ solved → SolvedBy budget (eval action w))
    (complete : 55882296 ≤ solved.card) : OuterDiameterLE budget := by
  apply diameter_of_canonical_job_count solved chosen certify
  rwa [canonicalJobs_card]

end Rubik.Cube.Odd.HTM.KernelCover
