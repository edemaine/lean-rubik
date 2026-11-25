module

public import Rubik.SolveEven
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

theorem approximation_slack_of_ratio (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < ratio ∧ 0 ≤ cubeCountingConstant - ε ∧
      61 / 2 + ε ≤ ratio * (cubeCountingConstant - ε) := by
  have hpos : 0 < ratio := (div_pos (by norm_num) countingConstant_pos).trans hRatio
  let gap := ratio * cubeCountingConstant - 61 / 2
  have hgap : 0 < gap := sub_pos.mpr ((div_lt_iff₀ countingConstant_pos).mp hRatio)
  let ε := gap / (2 * (ratio + 1))
  have hden : 0 < 2 * (ratio + 1) := by positivity
  have hε : 0 < ε := div_pos hgap hden
  have he : ε * (2 * (ratio + 1)) = gap := div_mul_cancel₀ _ hden.ne'
  have hcompare : 61 / 2 + ε ≤ ratio * (cubeCountingConstant - ε) := by
    change 0 < ratio * cubeCountingConstant - 61 / 2 at hgap
    change ε * (2 * (ratio + 1)) = ratio * cubeCountingConstant - 61 / 2 at he
    nlinarith only [he, hgap]
  have hc : 0 ≤ cubeCountingConstant - ε := by
    by_contra! h
    have hp := mul_neg_of_pos_of_neg hpos h
    linarith
  exact ⟨ε, hε, hpos, hc, hcompare⟩

/-- A move budget with a small positive slack implies the desired approximation
ratio on states outside a vanishing exceptional set. -/
theorem approximation_budget_of_ratio (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ cutoff : ℕ → ℕ,
      Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ (m : ℕ) (q : State m), ¬ Within (cutoff m) q →
        ∀ other : List (Move m), Solves other q →
          (61 / 2 + ε) * side m ^ 2 / lg (side m) ≤ ratio * other.length := by
  obtain ⟨ε, hε, hpos, hc, hcompare⟩ := approximation_slack_of_ratio ratio hRatio
  let cutoff (m : ℕ) : ℕ := ⌊(cubeCountingConstant - ε) * side m ^ 2 / lg (side m)⌋₊
  have hside (m : ℕ) : 0 < lg (side m) :=
    Real.logb_pos (by norm_num) (by unfold side; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hfloor (m : ℕ) : (cutoff m : ℝ) ≤ (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) :=
    Nat.floor_le (div_nonneg (mul_nonneg hc (sq_nonneg _)) (hside m).le)
  refine ⟨ε, hε, cutoff, lower_bound_almost_all ε hε cutoff (Eventually.of_forall hfloor), ?_⟩
  intro m q hq other hother
  have hout : (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) < (other.length : ℝ) := by
    by_contra! hle
    apply hq
    exact ⟨undo inverse other, by rw [undo_length]; exact Nat.le_floor hle, scramble_of_solution hother⟩
  calc
    _ ≤ (ratio * (cubeCountingConstant - ε)) * side m ^ 2 / lg (side m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcompare (sq_nonneg _)) (hside m).le
    _ ≤ _ := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hout.le hpos.le

/-- Each factor strictly above the limiting ratio bounds the executable solver
outside an exceptional set of vanishing relative size. -/
theorem solveEven_approximation_of_ratio (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m), ¬ Within (cutoff m) (execute scramble solved) →
        ∀ other : List (Move m), Solves other (execute scramble solved) →
          ((solveEven scramble).length : ℝ) ≤ ratio * other.length := by
  obtain ⟨ε, hε, cutoff, hcut, hbudget⟩ := approximation_budget_of_ratio ratio hRatio
  refine ⟨cutoff, hcut, ?_⟩
  filter_upwards [solveEven_upper ε hε] with m hm
  intro scramble hq other hother
  exact (hm scramble).trans (hbudget m _ hq other hother)

/-- Each factor strictly above the limiting ratio works outside an exceptional
set of vanishing relative size. -/
theorem approximation_almost_all_of_ratio (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), Solves word q.val ∧
          ∀ other : List (Move m), Solves other q.val →
            (word.length : ℝ) ≤ ratio * other.length := by
  obtain ⟨cutoff, hcut, happ⟩ := solveEven_approximation_of_ratio ratio hRatio
  refine ⟨cutoff, hcut, ?_⟩
  filter_upwards [happ] with m hm
  intro q hq
  obtain ⟨scramble, hs⟩ := q.property
  have hsolve := solveEven_correct scramble
  refine ⟨solveEven scramble, by simpa only [hs] using hsolve, ?_⟩
  simpa only [hs] using hm scramble (by simpa only [hs] using hq)

/-- The advertised factor 2.37 holds for all but a vanishing fraction of states. -/
theorem approximation_almost_all :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), Solves word q.val ∧
          ∀ other : List (Move m), Solves other q.val →
            (word.length : ℝ) ≤ (237 / 100 : ℝ) * other.length :=
  approximation_almost_all_of_ratio _ coefficient_ratio_lt

/-- The sharper three-decimal approximation factor holds for almost all
even-cube states as well. -/
theorem approximation_almost_all_2368 :
    ∃ cutoff : ℕ → ℕ, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        ∃ word : List (Move m), Solves word q.val ∧
          ∀ other : List (Move m), Solves other q.val →
            (word.length : ℝ) ≤ (2368 / 1000 : ℝ) * other.length :=
  approximation_almost_all_of_ratio _ coefficient_ratio_lt_2368

end Rubik.Cube
