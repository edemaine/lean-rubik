module

public import Rubik.FlatFourChoiceDeterministic
public import Rubik.FlatFourChoiceOdd
import Mathlib.Tactic

/-! Use the deterministic interior solver on odd flat cubes. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.Deterministic

noncomputable def solveOdd {m u : ℕ} (q : Odd.State m) (hu : 0 < u) : List (Odd.Move m) :=
  Odd.fourChoiceLift q u (solve (Odd.fourChoiceInput q u) hu)

theorem solveOdd_spec {m u : ℕ} (q : Odd.State m) (hu : 0 < u) (hu64 : 64 ≤ u)
    (hv : ∀ i j, valid (Odd.fourChoiceInput q u i j) = true) :
    Odd.execute (solveOdd q hu) q = (fun _ _ => false) ∧
      ((solveOdd q hu).length : ℝ) ≤ 6 * (m : ℝ) + 1 + budget m u := by
  let input := Odd.fourChoiceInput q u
  obtain ⟨hs, hb⟩ := solve_spec input hu hu64 hv
  refine ⟨Odd.execute_fourChoiceLift q u (preparation input u) (first (prepared input u) hu)
    (tail (prepared input u) hu) hs, ?_⟩
  have h : ((solveOdd q hu).length : ℝ) ≤ 6 * (m : ℝ) + 1 + (solve input hu).length := by
    exact_mod_cast Odd.fourChoiceLift_length_le q u (solve input hu)
  exact h.trans (add_le_add_right hb _)

end Rubik.Flat.FourChoice.Deterministic
