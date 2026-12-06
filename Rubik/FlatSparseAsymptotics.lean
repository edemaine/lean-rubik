module

public import Rubik.FlatSparseBudget
public import Rubik.FlatCounting
public import Rubik.Slotnet61Asymptotics
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Normalize the move budget for the two wide passes and one dense pass. -/

@[expose] public section

namespace Rubik.Flat.Sparse

open Filter
open Cube.Slotnet61
open scoped Topology

noncomputable def coefficientFor (w : ℕ) : ℝ := (1 + 2000 / (w : ℝ)) / 4

/-- The two wide passes each cost asymptotically 1000/1087 as much as the dense pass. -/
noncomputable def coefficient : ℝ := coefficientFor 1087

theorem coefficient_ratio_lt : coefficient / flatCountingConstant < 1099 / 1000 := by
  have hp : (2 : ℝ) ^ (168 : ℕ) < (6 : ℝ) ^ (65 : ℕ) := by norm_num
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  have hc : (168 / 260 : ℝ) < flatCountingConstant := by
    unfold flatCountingConstant lg
    norm_num at h ⊢
    linarith
  apply (div_lt_iff₀ (show 0 < flatCountingConstant by linarith)).mpr
  norm_num [coefficient, coefficientFor]
  linarith

private theorem budget_le_realGridBudget {m a : ℕ} {x ρ κ : ℝ} (hm : x = m)
    (ha : 1000 ≤ a) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hκ₂ : κ ≤ 2)
    (hx : 0 < x) (hu : 0 < widthUnitFor 1000 x)
    (hw : ((a * widthUnitFor 1000 x : ℕ) : ℝ) ≤ x) :
    let u := widthUnitFor 1000 x
    passBudget m (a * u) (1000 * u) (κ * m * ρ ^ u) + 6 * x ≤
      realGridBudgetFor 1000 ρ (4 * coefficientFor a) 0 x := by
  let u := widthUnitFor 1000 x
  let d : ℝ := (1000 * u : ℕ)
  let w : ℝ := (a * u : ℕ)
  let A := (2 : ℝ) ^ (1000 * u)
  let T := ρ ^ u
  have ha₀ : 0 < a := by omega
  have hw₀ : 0 < w := by unfold w; positivity
  have hd₀ : 0 < d := by unfold d; positivity
  have hratio : w = ((a : ℝ) / 1000) * d := by
    simp [w, d, Nat.cast_mul]
    ring
  have hdw : d ≤ w := by
    dsimp [d, w]
    exact_mod_cast Nat.mul_le_mul_right u ha
  have hd : d ≤ x := hdw.trans hw
  have hs (v : ℝ) (hv : 0 < v) (h : v ≤ x) : (x / v + 2) * v ≤ 3 * x := by
    rw [add_mul, div_mul_cancel₀ _ hv.ne']
    linarith
  have hlead : 2 * (x / w) + x / d = 4 * coefficientFor a * (x / d) := by
    rw [hratio]
    unfold coefficientFor
    have hae : (a : ℝ) ≠ 0 := by exact_mod_cast ha₀.ne'
    field_simp [hae, hd₀.ne']; ring
  calc
    _ = x * (4 * coefficientFor a * (x / d) + 204) +
        4 * ((x / w + 2) * w) * (A + κ * x * T) +
        2 * ((x / d + 2) * d) * A := by
      unfold passBudget
      rw [← hm]
      change 192 * x + 2 * (x / w + 2) * (x + 2 * w * (A + κ * x * T)) +
        (x / d + 2) * (x + 2 * d * A) + 6 * x = _
      linear_combination x * hlead
    _ ≤ x * (4 * coefficientFor a * (x / d) + 204) +
        4 * (3 * x) * (A + κ * x * T) + 2 * (3 * x) * A := by
      have ht : 0 ≤ T := by exact pow_nonneg hρ _
      have ha : 0 ≤ A := by positivity
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs _ hw₀ hw) (by norm_num)) (by positivity)))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs _ hd₀ hd) (by norm_num)) ha)
    _ = x * (4 * coefficientFor a * (x / d) + (204 + 18 * A + 12 * (κ * x * T))) := by ring
    _ ≤ _ := by
      have ht : 0 ≤ T := by exact pow_nonneg hρ _
      have ha : 0 ≤ A := by positivity
      change _ ≤ x * (4 * coefficientFor a * (x / d) + 61 * (808 + 208 * A + 208 * x * T)) +
        (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
        0 * x + 144 * x * superWidth x
      have hmain : 204 + 18 * A + 12 * (κ * x * T) ≤ 61 * (808 + 208 * A + 208 * x * T) := by
        have hk := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hκ₂ hx.le) ht
        nlinarith only [ha, mul_nonneg hx.le ht, hk]
      have hbig := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (4 * coefficientFor a * (x / d))) hmain) hx.le
      apply hbig.trans
      have hrest : 0 ≤ (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
          0 * x + 144 * x * superWidth x := by positivity
      linarith only [hrest]

theorem passBudget_eventually {a start : ℕ} (ha : 1000 ≤ a) (ha₂ : a ≤ 2000)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hκ : 0 ≤ κ) (hκ₂ : κ ≤ 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let u := widthUnitFor 1000 (m : ℝ)
      start ≤ u ∧ passBudget m (a * u) (1000 * u) (κ * m * ρ ^ u) + 6 * (m : ℝ) ≤
        (coefficientFor a + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have h := realGridBudgetFor_normalized_tendsto (b := 1000) (by decide) hρ hρ₁
    (4 * coefficientFor a) 0
  rw [show 4 * coefficientFor a / 4 = coefficientFor a by ring] at h
  have hmain := (tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hε)
  have hw := widthUnitFor_tendsto (b := 1000) (by decide)
  have hlog := (tendsto_order.mp log_div_tendsto).2 (1 / 2) (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hmain,
    tendsto_natCast_atTop_atTop.eventually (hw.eventually_gt_atTop 0),
    tendsto_natCast_atTop_atTop.eventually (hw.eventually_ge_atTop start),
    tendsto_natCast_atTop_atTop.eventually hlog,
    tendsto_natCast_atTop_atTop.eventually stripWidth_le_lg,
    eventually_ge_atTop (2 : ℕ)] with m hm hu hstart hlog hstrip hm₂
  let x : ℝ := m
  let u := widthUnitFor 1000 x
  have hx₂ : 2 ≤ x := by dsimp [x]; exact_mod_cast hm₂
  have hx : 0 < x := by linarith
  have hlg : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
  have hd : (denseWidthFor 1000 x : ℝ) ≤ lg x :=
    (by exact_mod_cast denseWidthFor_le 1000 hx₂ : (denseWidthFor 1000 x : ℝ) ≤ stripWidth x).trans
      hstrip
  have hlx : lg x < (1 / 2 : ℝ) * x := (div_lt_iff₀ hx).mp hlog
  have hwu : ((a * u : ℕ) : ℝ) ≤ 2 * (denseWidthFor 1000 x : ℝ) := by
    unfold denseWidthFor u
    exact_mod_cast (show a * widthUnitFor 1000 x ≤ 2 * (1000 * widthUnitFor 1000 x) by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ha₂)
  have hwide : ((a * u : ℕ) : ℝ) ≤ x := by linarith only [hwu, hd, hlx]
  refine ⟨hstart, (budget_le_realGridBudget rfl ha hρ hκ hκ₂ hx hu hwide).trans ?_⟩
  apply (le_div_iff₀ hlg).mpr
  exact ((div_lt_iff₀ (show 0 < (2 * x) ^ 2 by positivity)).mp hm).le

theorem budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let u := widthUnitFor 1000 (m : ℝ)
      0 < u ∧ budget m u + 6 * (m : ℝ) ≤
        (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  simpa only [coefficient, Nat.succ_le_iff, budget, wide, dense, one_mul] using
    passBudget_eventually (a := 1087) (start := 1) (by decide) (by decide)
      (ρ := decay) (κ := 1) (by unfold decay; norm_num) (by unfold decay; norm_num)
      (by norm_num) (by norm_num) ε hε

/-- An even flat board can be solved within the improved asymptotic move budget. -/
theorem flat_even_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : Word m,
      ∃ word : Word m, execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [budget_eventually ε hε] with m hm
  intro scramble
  obtain ⟨a, hs, hl⟩ := solve_with_preparation hm.1 _ (execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl))
  exact ⟨_, hs, hl.trans ((le_add_of_nonneg_right (by positivity)).trans hm.2)⟩

end Rubik.Flat.Sparse
