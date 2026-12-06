module

public import Rubik.FlatPairedBudget
public import Rubik.FlatSparseOdd
import Mathlib.Tactic

/-! The paired passes permit a wider strip than separate sparse encodings. -/

@[expose] public section

namespace Rubik.Flat.Paired

open Filter
open Sparse (Word)
open Cube.Slotnet61 (widthUnitFor)
open scoped Topology

/-- The strip widths of the three passes have ratios 1198 : 1198 : 1000. -/
noncomputable def coefficient : ℝ := Sparse.coefficientFor 1198

theorem coefficient_eq : coefficient = (1599 / 2396 : ℝ) := by
  norm_num [coefficient, Sparse.coefficientFor]

theorem coefficient_ratio_lt : coefficient / flatCountingConstant < 1033 / 1000 := by
  have hp : (2 : ℝ) ^ (168 : ℕ) < (6 : ℝ) ^ (65 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  have hc : (168 / 260 : ℝ) < flatCountingConstant := by
    unfold flatCountingConstant lg
    norm_num at h ⊢
    linarith
  rw [coefficient_eq]
  apply (div_lt_iff₀ (show 0 < flatCountingConstant by linarith)).mpr
  linarith

theorem budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let u := widthUnitFor 1000 (m : ℝ)
      15 ≤ u ∧ budget m u + 6 * (m : ℝ) ≤
        (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  simpa only [coefficient, budget, wide, halfWidth, dense, ← Nat.mul_assoc] using
    Sparse.passBudget_eventually (a := 1198) (start := 15) (by decide) (by decide)
      (ρ := decay) (κ := 2) (by unfold decay; norm_num) (by unfold decay; norm_num)
      (by norm_num) (by norm_num) ε hε

/-- The paired masks give the improved asymptotic bound for even flat cubes. -/
theorem flat_even_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : Word m,
      ∃ word : Word m, execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [budget_eventually ε hε] with m hm
  intro scramble
  obtain ⟨a, hs, hl⟩ := solve_with_preparation hm.1 _
    (execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl))
  exact ⟨_, hs, hl.trans ((le_add_of_nonneg_right (by positivity)).trans hm.2)⟩

end Rubik.Flat.Paired

namespace Rubik.Flat.Odd

open Filter
open scoped Topology

theorem flat_odd_paired_solve {m u : ℕ} (hu : 15 ≤ u) (scramble : List (Move m)) :
    ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
      (word.length : ℝ) ≤ 5 * (m : ℝ) + 1 + Paired.budget m u :=
  solve_prepared_phases scramble (Paired.wide u) (Paired.dense u) (Paired.budget m u)
    (fun s q => match s with
      | 0 => Paired.mask q u false
      | 1 => Paired.mask q u true
      | 2 => Sparse.hit q (Paired.wide u) (Paired.dense u) 2)
    (Paired.solve_with_preparation hu)

/-- The paired masks give the same improved coefficient for odd flat cubes. -/
theorem flat_odd_paired_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), execute word (execute scramble (fun _ _ => false)) = (fun _ _ => false) ∧
        (word.length : ℝ) ≤ (Paired.coefficient + ε) *
          (2 * (m : ℝ) + 1) ^ 2 / lg (2 * (m : ℝ) + 1) := by
  let c : ℝ := Paired.coefficient + ε / 2
  have hc : 0 < c := by unfold c; rw [Paired.coefficient_eq]; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Paired.budget_eventually (ε / 2) (by positivity), shift_side δ hδ,
    eventually_ge_atTop (1 : ℕ)] with m hm hshift hm₁
  intro scramble
  obtain ⟨word, hs, hl⟩ := flat_odd_paired_solve hm.1 scramble
  refine ⟨word, hs, ?_⟩
  let n := 2 * (m : ℝ)
  have hwidth : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hfactor : c * (1 + δ) = Paired.coefficient + ε := by unfold δ; field_simp; unfold c; ring
  calc
    _ ≤ Paired.budget m (Cube.Slotnet61.widthUnitFor 1000 m) + 6 * (m : ℝ) := by
      linarith only [hl, hwidth]
    _ ≤ c * n ^ 2 / lg n := hm.2
    _ ≤ c * ((1 + δ) * (n + 1) ^ 2 / lg (n + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Flat.Odd
