module

public import Rubik.OddHTMKernelCanonicalCensus
public import Rubik.OddHTMKernelShortHintsChecked
import Mathlib.Tactic

/-! Combine the short coset certificates with a cover of the deeper canonical cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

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
