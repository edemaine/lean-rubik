module

public import Rubik.OddExceptional
public import Rubik.ScopedPackets
import Mathlib.Tactic

/-! Expose the individual shared and local packets used for odd-cube
preprocessing. -/

@[expose] public section

namespace Rubik.Cube.Odd

theorem localAction_inverse {m : Nat} (i : Option (Fin (m + 1))) (t : Move m) :
    localAction i (inverse t) = (localAction i t)⁻¹ := by
  rcases t with ⟨a, _ | ⟨d, b⟩, angle⟩
  · cases angle <;> simp [localAction, inverse, ← inverse_perm]
  · by_cases hd : d = 0 <;> by_cases hi : i = some d <;>
      cases angle <;> simp [localAction, inverse, hd, hi, ← inverse_perm]

private theorem scope_inverse {m : Nat} (t : Move m) : scope (inverse t) = scope t := by
  rcases t with ⟨a, c, angle⟩
  cases angle <;> rfl

private theorem localAction_shared {m : Nat} (i : Option (Fin (m + 1))) (t : Move m)
    (h : scope t = none) : localAction i t = localAction none t := by
  rcases t with ⟨a, _ | ⟨d, side⟩, angle⟩
  · rfl
  · by_cases hd : d = 0 <;> simp_all [scope, localAction]

private theorem localAction_skip {m : Nat} (i : Option (Fin (m + 1))) (t : Move m)
    (h : scope t ≠ none) (hi : scope t ≠ i) : localAction i t = 1 := by
  rcases t with ⟨a, _ | ⟨d, side⟩, angle⟩
  · exact (h rfl).elim
  · by_cases hd : d = 0
    · exact (h (by simp [scope, hd])).elim
    · have hn : i ≠ some d := by simpa [scope, hd, eq_comm] using hi
      simp [localAction, hd, hn]

/-- A bounded shared packet and independent bounded corrections suffice
for the odd cube's fixed five-by-five references. -/
theorem exceptional_packets {m : Nat} (w : List (Move m)) :
    ∃ (shared : List (Move m)) (packets : Fin (m + 1) → List (Move m)),
      shared.length ≤ exceptionalConstant ∧ (∀ t ∈ shared, scope t = none) ∧
      ∀ i, (packets i).length ≤ exceptionalConstant ∧
        (∀ t ∈ packets i, scope t = none ∨ scope t = some i) ∧
        eval (localAction none) (packets i) = 1 ∧
        eval (localAction (some i)) (shared ++ packets i) = eval (localAction (some i)) w ∧
        ∀ j : Fin (m + 1), j ≠ i → eval (localAction (some j)) (packets i) = 1 := by
  classical
  let := localFintype
  exact scopedPackets scope inverse localAction scope_inverse localAction_inverse
    localAction_shared localAction_skip w

end Rubik.Cube.Odd
