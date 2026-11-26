module

public import Rubik.OddHTMKernelFiveTurnRoster

/-! Separate the finite set of five-turn cases from the deeper canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

attribute [local irreducible] canonicalJobs fiveTurnRosterKeys keysBeyondShallow

theorem keysBeyondShallow_partition :
    keysBeyondShallow = (fiveTurnRosterKeys \ shallowRosterKeys) ∪ keysBeyondFiveTurnRoster := by
  ext key
  have beyondCanonical : key ∈ keysBeyondShallow → key ∈ canonicalJobs :=
    fun member => keysBeyondShallow_subset member
  have fiveCanonical : key ∈ fiveTurnRosterKeys → key ∈ canonicalJobs :=
    fun member => fiveTurnRosterKeys_subset member
  have shallowFive : key ∈ shallowRosterKeys → key ∈ fiveTurnRosterKeys :=
    fun member => shallowRosterKeys_subset_fiveTurn member
  by_cases beyond : key ∈ keysBeyondShallow <;> by_cases five : key ∈ fiveTurnRosterKeys
  · have shallow : key ∉ shallowRosterKeys :=
      fun member => (Finset.mem_sdiff.mp member).2 beyond
    simp only [beyond, five, shallow, Finset.mem_sdiff, Finset.mem_union, true_and, not_false_eq_true, true_or]
  · exact iff_of_true beyond (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨beyondCanonical beyond, five⟩)))
  · have shallow : key ∈ shallowRosterKeys := Finset.mem_sdiff.mpr ⟨fiveCanonical five, beyond⟩
    simp only [beyond, five, shallow, keysBeyondFiveTurnRoster, Finset.mem_sdiff, Finset.mem_union, not_true_eq_false,
      and_false, false_or]
  · have canonical : key ∉ canonicalJobs := by
      intro member
      exact five (shallowFive (Finset.mem_sdiff.mpr ⟨member, beyond⟩))
    simp only [beyond, five, canonical, keysBeyondFiveTurnRoster, Finset.mem_sdiff, Finset.mem_union, false_and, false_or]

theorem keysBeyondFiveTurnRoster_no_short_entry {w : List Turn}
    (member : validWordKey w ∈ keysBeyondFiveTurnRoster) (entry : List Turn) (short : entry.length ≤ 5) :
    eval action entry * eval action w ∉ phaseStabilizer := by
  intro enters
  let representative := undo inverseTurn entry
  have phase : phaseOne (eval action w) = phaseOne (eval action representative) := by
    apply phaseOne_eq_iff.mpr
    rw [eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact enters
  have same : jobKey representative = jobKey w := by
    simpa only [decodeJobKey_word] using congrArg decodeJobKey phase.symm
  have key : validWordKey representative = validWordKey w := by
    apply ValidJobKey.rank_injective
    apply Fin.ext
    simpa only [ValidJobKey.rank_val, validWordKey_unpack] using congrArg packedJobAddress same
  have ⟨canonical, outside⟩ := Finset.mem_sdiff.mp member
  have length : representative.length ≤ 5 := by simpa only [representative, undo_length] using short
  exact outside ((mem_fiveTurnRosterKeys_iff _).mpr ⟨canonical, representative, length, key⟩)

theorem solveBeyondShallow_of_five_and_deeper
    (five : ∀ w : List Turn, validWordKey w ∈ fiveTurnRosterKeys \ shallowRosterKeys → SolvedBy 20 (eval action w))
    (deep : ∀ w : List Turn, IsCanonical (jobKey w) →
      (∀ entry : List Turn, entry.length ≤ 5 → eval action entry * eval action w ∉ phaseStabilizer) →
      SolvedBy 20 (eval action w))
    (w : List Turn) (member : validWordKey w ∈ keysBeyondShallow) : SolvedBy 20 (eval action w) := by
  rw [keysBeyondShallow_partition] at member
  rcases Finset.mem_union.mp member with short | long
  · exact five w short
  · have canonical := (mem_canonicalJobs (validWordKey w)).mp (Finset.mem_sdiff.mp long).1
    rw [validWordKey_unpack] at canonical
    exact deep w canonical (keysBeyondFiveTurnRoster_no_short_entry long)

end Rubik.Cube.Odd.HTM.KernelCover
