module

public import Rubik.OddHTMKernelCanonicalCensus
import Mathlib.Tactic

/-! Assemble independently verified batches of canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] canonicalJobs

/-- Keys in a certificate batch given by coset representatives. -/
def batchKeys (words : List (List Turn)) : Finset ValidJobKey :=
  (words.map validWordKey).toFinset

theorem mem_batchKeys {words : List (List Turn)} {k : ValidJobKey} :
    k ∈ batchKeys words ↔ ∃ w ∈ words, validWordKey w = k :=
  List.mem_toFinset.trans List.mem_map

theorem batchKeys_subset {words : List (List Turn)}
    (checked : ∀ w ∈ words, IsCanonical (jobKey w)) : batchKeys words ⊆ canonicalJobs := by
  intro k hk
  have find : ∃ w ∈ words, validWordKey w = k := (mem_batchKeys (words := words) (k := k)).mp hk
  have canonical : IsCanonical k.unpack := by
    refine Exists.elim find (fun w hw => ?_)
    rw [← hw.2, validWordKey_unpack]
    exact checked w hw.1
  exact (mem_canonicalJobs k).mpr canonical

theorem batchKeys_card {words : List (List Turn)}
    (ranks : (words.map fun w => packedJobAddress (jobKey w)).Nodup) :
    (batchKeys words).card = words.length := by
  unfold batchKeys
  rw [List.toFinset_card_of_nodup, List.length_map]
  apply List.Nodup.of_map (fun k : ValidJobKey => k.rank.val)
  simpa only [List.map_map, Function.comp_def, ValidJobKey.rank_val, validWordKey_unpack] using ranks

theorem batchKeys_solved {budget : Nat} {words : List (List Turn)}
    (solve : ∀ w ∈ words, ∀ g ∈ cubeGroup, phaseOne g = phaseOne (eval action w) → SolvedBy budget g)
    (w : List Turn) (mem : validWordKey w ∈ batchKeys words) : SolvedBy budget (eval action w) := by
  have found := (mem_batchKeys (words := words) (k := validWordKey w)).mp mem
  refine Exists.elim found (fun v hv => ?_)
  have same : jobKey w = jobKey v := by
    simpa only [validWordKey_unpack] using congrArg ValidJobKey.unpack hv.2.symm
  exact solve v hv.1 (eval action w) (word_mem_cubeGroup w) (phaseOne_of_jobKey_eq same)

/-- Each verified key removes one obligation from the canonical census. -/
theorem remainingCanonical_card {solved : Finset ValidJobKey} (subset : solved ⊆ canonicalJobs) :
    (canonicalJobs \ solved).card = 55882296 - solved.card := by
  rw [Finset.card_sdiff_of_subset subset, canonicalJobs_card]

/-- Two disjoint batches that reach the census suffice for the diameter bound. -/
theorem diameter_of_disjoint_canonical_batches {budget : Nat} {first second : Finset ValidJobKey}
    (firstSub : first ⊆ canonicalJobs) (secondSub : second ⊆ canonicalJobs)
    (separate : Disjoint first second)
    (firstSolved : ∀ w : List Turn, validWordKey w ∈ first → SolvedBy budget (eval action w))
    (secondSolved : ∀ w : List Turn, validWordKey w ∈ second → SolvedBy budget (eval action w))
    (complete : 55882296 ≤ first.card + second.card) : OuterDiameterLE budget := by
  apply diameter_of_counted_canonical_jobs (first ∪ second) (Finset.union_subset firstSub secondSub)
  · intro w hw
    exact (Finset.mem_union.mp hw).elim (firstSolved w) (secondSolved w)
  · rwa [Finset.card_union_of_disjoint separate]

end Rubik.Cube.Odd.HTM.KernelCover
