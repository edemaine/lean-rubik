module

public import Rubik.Counting
public import Rubik.ExceptionalBound
import Mathlib.Data.Fintype.Pi

/-! Bounds on the number of physical states at a bounded move distance. -/

@[expose] public section

namespace Rubik.Cube

def Within {m : ℕ} (L : ℕ) (q : State m) : Prop :=
  ∃ word : List (Move m), word.length ≤ L ∧ execute word solved = q

/-- The counting bound in the slice-turn metric, with one padding letter
so the count includes all lengths at most `L`. -/
theorem cube_ball_card_le (m L : ℕ) :
    Nat.card {q : State m // Within L q} ≤ (9 * (2 * (m + 1)) + 1) ^ L := by
  classical
  let := Fintype.ofFinite {q : State m // Within L q}
  let word (q : {q : State m // Within L q}) := q.property.choose
  have hlen (q : {q : State m // Within L q}) : (word q).length ≤ L :=
    q.property.choose_spec.1
  have hinj : Function.Injective word := by
    intro s t h
    apply Subtype.ext
    have hs : execute (word s) solved = s.val := s.property.choose_spec.2
    have ht : execute (word t) solved = t.val := t.property.choose_spec.2
    exact hs.symm.trans ((congrArg (fun w => execute w solved) h).trans ht)
  rw [Nat.card_eq_fintype_card, ← card_moves m]
  exact card_le_of_short_words L word hinj hlen

end Rubik.Cube
