module

public import Rubik.FlatFourChoiceBudget
public import Rubik.FlatCounting
public import Rubik.Slotnet61Asymptotics
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Normalize the budget for one four-choice pass and two binary passes. -/

@[expose] public section

namespace Rubik.Flat.FourChoice

open Filter Cube.Slotnet61
open Sparse (Word)
open scoped Topology

noncomputable def coefficient : ℝ := 209871 / 319742

theorem coefficient_lt_previous : coefficient < 413 / 626 := by norm_num [coefficient]

theorem coefficient_lt_previous_four_choice : coefficient < 419 / 638 := by norm_num [coefficient]

theorem coefficient_lt_previous_refinement : coefficient < 2623 / 3996 := by
  norm_num [coefficient]

theorem coefficient_ratio_lt : coefficient / flatCountingConstant < 10157 / 10000 := by
  have hp : (2 : ℝ) ^ (928 : ℕ) < (6 : ℝ) ^ (359 : ℕ) := by
    exact_mod_cast (by decide +kernel : (2 : ℕ) ^ 928 < 6 ^ 359)
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  have hc : (928 / 1436 : ℝ) < flatCountingConstant := by
    unfold flatCountingConstant lg
    norm_num at h ⊢
    linarith
  apply (div_lt_iff₀ (show 0 < flatCountingConstant by linarith)).mpr
  norm_num [coefficient]
  linarith

private theorem budget_le_realGridBudget {m : ℕ} {x : ℝ} (hm : x = m)
    (hx : 0 < x) (hu : 0 < widthUnitFor 100000 x)
    (hw : (wide (widthUnitFor 100000 x) : ℝ) ≤ x) :
    budget m (widthUnitFor 100000 x) + 7 * x ≤
      realGridBudgetFor 100000 decay (4 * coefficient) 0 x := by
  let u := widthUnitFor 100000 x
  let d : ℝ := (100000 * u : ℕ)
  let w : ℝ := (wide u : ℕ)
  let A := (2 : ℝ) ^ (100000 * u)
  let T := decay ^ u
  have hw₀ : 0 < w := by unfold w wide; positivity
  have hd₀ : 0 < d := by unfold d; positivity
  have hratio : w = (159871 / 100000 : ℝ) * d := by
    simp [w, d, wide, Nat.cast_mul]
    ring
  have hd : d ≤ x := by linarith only [hratio, hw, hd₀]
  have hs (v : ℝ) (hv : 0 < v) (h : v ≤ x) : (x / v + 2) * v ≤ 3 * x := by
    rw [add_mul, div_mul_cancel₀ _ hv.ne']
    linarith
  have hlead : x / w + 2 * (x / d) = 4 * coefficient * (x / d) := by
    rw [hratio]
    unfold coefficient
    field_simp
    ring
  calc
    _ = x * (4 * coefficient * (x / d) + 206) +
        4 * ((x / w + 2) * w) * (A + 3 * x * T) +
        4 * ((x / d + 2) * d) * A := by
      unfold budget
      rw [← hm]
      change 193 * x + (x / w + 2) * (x + 4 * w * (A + 3 * x * T)) +
        2 * (x / d + 2) * (x + 2 * d * A) + 7 * x = _
      linear_combination x * hlead
    _ ≤ x * (4 * coefficient * (x / d) + 206) +
        4 * (3 * x) * (A + 3 * x * T) + 4 * (3 * x) * A := by
      have ht : 0 ≤ T := by unfold T decay; positivity
      have ha : 0 ≤ A := by positivity
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs _ hw₀ hw) (by norm_num)) (by positivity)))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs _ hd₀ hd) (by norm_num)) ha)
    _ = x * (4 * coefficient * (x / d) + (206 + 24 * A + 36 * x * T)) := by ring
    _ ≤ _ := by
      have ht : 0 ≤ T := by unfold T decay; positivity
      have ha : 0 ≤ A := by positivity
      change _ ≤ x * (4 * coefficient * (x / d) + 61 * (808 + 208 * A + 208 * x * T)) +
        (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
        0 * x + 144 * x * superWidth x
      have hmain : 206 + 24 * A + 36 * x * T ≤ 61 * (808 + 208 * A + 208 * x * T) := by
        nlinarith only [ha, mul_nonneg hx.le ht]
      have hbig := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (4 * coefficient * (x / d))) hmain) hx.le
      apply hbig.trans
      have hrest : 0 ≤ (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
          0 * x + 144 * x * superWidth x := by positivity
      linarith only [hrest]

theorem budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let u := widthUnitFor 100000 (m : ℝ)
      20 ≤ u ∧ budget m u + 7 * (m : ℝ) ≤
        (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have hρ : 0 ≤ decay := by unfold decay; norm_num
  have hρ₁ : decay < 1 := by unfold decay; norm_num
  have h := realGridBudgetFor_normalized_tendsto (b := 100000) (by decide) hρ hρ₁
    (4 * coefficient) 0
  rw [show 4 * coefficient / 4 = coefficient by ring] at h
  have hmain := (tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hε)
  have hw := (widthUnitFor_tendsto (b := 100000) (by decide)).eventually_ge_atTop 20
  have hlog := (tendsto_order.mp log_div_tendsto).2 (1 / 2) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hmain,
    tendsto_natCast_atTop_atTop.eventually hw, tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually stripWidth_le_lg,
    eventually_ge_atTop (2 : ℕ)] with m hm hu hlog hstrip hm₂
  let x : ℝ := m
  have hx₂ : 2 ≤ x := by dsimp [x]; exact_mod_cast hm₂
  have hx : 0 < x := by linarith
  have hlg : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
  have hd : (denseWidthFor 100000 x : ℝ) ≤ lg x :=
    (by exact_mod_cast denseWidthFor_le 100000 hx₂ : (denseWidthFor 100000 x : ℝ) ≤ stripWidth x).trans hstrip
  have hlx : lg x < (1 / 2 : ℝ) * x := (div_lt_iff₀ hx).mp hlog
  have hwide : (wide (widthUnitFor 100000 x) : ℝ) ≤ x := by
    simp only [wide, denseWidthFor, Nat.cast_mul, Nat.cast_ofNat] at hd ⊢
    linarith
  refine ⟨hu, (budget_le_realGridBudget rfl hx (by omega) hwide).trans ?_⟩
  apply (le_div_iff₀ hlg).mpr
  exact ((div_lt_iff₀ (show 0 < (2 * x) ^ 2 by positivity)).mp hm).le

theorem flat_even_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : Word m,
      ∃ word : Word m, execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [budget_eventually ε hε] with m hm
  intro scramble
  obtain ⟨a, hs, hl⟩ := solve_with_preparation hm.1 _
    (execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl))
  exact ⟨_, hs, hl.trans ((le_add_of_nonneg_right (by positivity)).trans hm.2)⟩

end Rubik.Flat.FourChoice
