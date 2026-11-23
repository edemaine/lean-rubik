module

public import Rubik.WholeCube
public import Rubik.LowerBound
import Mathlib.Tactic

/-! For all but a vanishing fraction of inputs, the 30.5 move bound is
strictly within a factor 2.37 of the optimal move count. -/

@[expose] public section

namespace Rubik.Cube

open Filter
open scoped Topology

theorem scramble_of_solution {m : ℕ} {q : State m} {word : List (Move m)}
    (h : Solves word q) : execute (undo inverse word) solved = q := by
  change execute word q = solved at h
  rw [← h]
  funext s
  simp only [execute, Function.comp_apply, eval_undo _ _ inverse_perm]
  exact congrArg q ((eval permutation word).symm_apply_apply s)

private theorem countingConstant_pos : 0 < cubeCountingConstant := by
  have h : (1 : ℝ) < (orbitColorCount : ℝ) := by exact_mod_cast (show 1 < orbitColorCount by decide)
  exact div_pos (Real.logb_pos (by norm_num) h) (by norm_num)

/-- There is an exceptional set of vanishing relative size outside which
a solution uses at most 2.37 times the length of any solution. -/
theorem approximation_almost_all :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), Solves word q.val ∧
          ∀ other : List (Move m), Solves other q.val →
            (word.length : ℝ) ≤ (237 / 100 : ℝ) * other.length := by
  let ε := ((237 / 100 : ℝ) * cubeCountingConstant - 61 / 2) / 10
  have hgap := (div_lt_iff₀ countingConstant_pos).mp coefficient_ratio_lt
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hcompare : 61 / 2 + ε ≤ (237 / 100 : ℝ) * (cubeCountingConstant - ε) := by
    dsimp [ε]
    linarith
  have hc : 0 ≤ cubeCountingConstant - ε := by linarith
  let cutoff (m : ℕ) : ℕ := ⌊(cubeCountingConstant - ε) * side m ^ 2 / lg (side m)⌋₊
  have hside (m : ℕ) : 0 < lg (side m) :=
    Real.logb_pos (by norm_num) (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hfloor (m : ℕ) : (cutoff m : ℝ) ≤ (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) :=
    Nat.floor_le (div_nonneg (mul_nonneg hc (sq_nonneg _)) (hside m).le)
  refine ⟨cutoff, lower_bound_almost_all ε hε cutoff (Eventually.of_forall hfloor), ?_⟩
  filter_upwards [even_cube_upper ε hε] with m hupper
  intro q hq
  obtain ⟨scramble, hs⟩ := q.property
  obtain ⟨word, hsolve, hlen⟩ := hupper scramble
  rw [hs] at hsolve
  refine ⟨word, hsolve, ?_⟩
  intro other hother
  have hout : (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) < (other.length : ℝ) := by
    by_contra! hle
    apply hq
    exact ⟨undo inverse other, by rw [undo_length]; exact Nat.le_floor hle, scramble_of_solution hother⟩
  calc
    _ ≤ (61 / 2 + ε) * side m ^ 2 / lg (side m) := hlen
    _ ≤ ((237 / 100 : ℝ) * (cubeCountingConstant - ε)) * side m ^ 2 / lg (side m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcompare (sq_nonneg _)) (hside m).le
    _ ≤ _ := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hout.le (by norm_num)

end Rubik.Cube
