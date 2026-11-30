module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! The strip width and the leading term of the move bound (§3.3 and §4.5). -/

@[expose] public section

namespace Rubik

open Filter Asymptotics
open scoped Topology

noncomputable def lg (x : ℝ) : ℝ := Real.logb 2 x

noncomputable def stripWidth (x : ℝ) : ℕ := ⌊lg x - 2 * lg (lg x)⌋₊

private theorem lg_tendsto : Tendsto lg atTop atTop :=
  Real.tendsto_logb_atTop (by norm_num)

private theorem lg_div_tendsto : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
  Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero

private theorem inv_lg_tendsto : Tendsto (fun x => (lg x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp lg_tendsto

private theorem rawWidth_nonneg : ∀ᶠ x in atTop, 0 ≤ lg x - 2 * lg (lg x) := by
  have hsmall : ∀ᶠ x in atTop, lg (lg x) / lg x < 1 / 2 :=
    (tendsto_order.mp (lg_div_tendsto.comp lg_tendsto)).2 _ (by norm_num)
  filter_upwards [hsmall, lg_tendsto.eventually_gt_atTop (0 : ℝ)] with x hs hx
  have hh := (div_lt_iff₀ hx).mp hs
  linarith

theorem stripWidth_div_lg_tendsto :
    Tendsto (fun x => (stripWidth x : ℝ) / lg x) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun x => 1 - 2 * (lg (lg x) / lg x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((lg_div_tendsto.comp lg_tendsto).const_mul (2 : ℝ))
  have h₂ : Tendsto (fun x => 1 - 2 * (lg (lg x) / lg x) - (lg x)⁻¹) atTop (𝓝 1) := by
    simpa using h₁.sub inv_lg_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ h₁ ?_ ?_
  · filter_upwards [lg_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    have h := (Nat.sub_one_lt_floor (lg x - 2 * lg (lg x))).le
    calc
      _ = (lg x - 2 * lg (lg x) - 1) / lg x := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h hx.le
  · filter_upwards [rawWidth_nonneg, lg_tendsto.eventually_gt_atTop (0 : ℝ)] with x hraw hx
    calc
      _ ≤ (lg x - 2 * lg (lg x)) / lg x := div_le_div_of_nonneg_right (Nat.floor_le hraw) hx.le
      _ = _ := by field_simp

theorem stripWidth_eventually_pos : ∀ᶠ x in atTop, 0 < stripWidth x := by
  have hsmall : ∀ᶠ x in atTop, (0 : ℝ) < (stripWidth x : ℝ) / lg x :=
    (tendsto_order.mp stripWidth_div_lg_tendsto).1 _ zero_lt_one
  filter_upwards [hsmall] with x hx
  by_contra! hz
  have he : stripWidth x = 0 := Nat.eq_zero_of_le_zero hz
  simp [he] at hx

theorem stripWidth_le_lg : ∀ᶠ x in atTop, (stripWidth x : ℝ) ≤ lg x := by
  filter_upwards [rawWidth_nonneg, lg_tendsto.eventually_gt_atTop (1 : ℝ)] with x hw hx
  have hlog : 0 ≤ lg (lg x) := (Real.logb_pos (by norm_num) hx).le
  exact (Nat.floor_le hw).trans (by linarith)

/-- The subtraction of two iterated logarithms pays for visiting row settings. -/
theorem pow_stripWidth_le :
    ∀ᶠ x in atTop, (2 : ℝ) ^ stripWidth x ≤ x / (lg x) ^ 2 := by
  filter_upwards [rawWidth_nonneg, lg_tendsto.eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop (0 : ℝ)] with x hw hl hx
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ) ^ (lg x - 2 * lg (lg x)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hw)
    _ = _ := by
      rw [Real.rpow_sub (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
      simp only [lg]
      rw [Real.rpow_logb (by norm_num) (by norm_num) hx,
        Real.rpow_logb (by norm_num) (by norm_num) (show 0 < Real.logb 2 x from hl)]
      norm_cast

/-- Rectangle overhead is negligible compared with the number of columns. -/
theorem strip_overhead_tendsto (fixed rowCost : ℝ) (hf : 0 ≤ fixed) (hr : 0 ≤ rowCost) :
    Tendsto (fun x => (fixed + rowCost * stripWidth x) * (2 : ℝ) ^ stripWidth x / x)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun x => fixed * ((lg x)⁻¹ * (lg x)⁻¹) + rowCost * (lg x)⁻¹)
      atTop (𝓝 0) := by
    simpa using ((inv_lg_tendsto.mul inv_lg_tendsto).const_mul fixed).add
      (inv_lg_tendsto.const_mul rowCost)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [stripWidth_le_lg, pow_stripWidth_le,
      lg_tendsto.eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (0 : ℝ)] with x hw hp hl hx
    calc
      _ ≤ (fixed + rowCost * lg x) * (x / (lg x) ^ 2) / x := by gcongr
      _ = _ := by field_simp


/-- The real-valued upper bound rounds the number of strips up to at most
`x / stripWidth x + 1`, where `x` is the number of rows and columns. -/
noncomputable def stageCost (fixed rowCost columnCost x : ℝ) : ℝ :=
  (x / (stripWidth x : ℝ) + 1) *
    (columnCost * x + (fixed + rowCost * stripWidth x) * (2 : ℝ) ^ stripWidth x)

/-- The normalized cost of one stage tends to one quarter of its per-column cost.
In particular a stage with two moves per column contributes a leading factor of 1/2. -/
theorem stageCost_normalized_tendsto (fixed rowCost columnCost : ℝ)
    (hf : 0 ≤ fixed) (hr : 0 ≤ rowCost) :
    Tendsto (fun x => stageCost fixed rowCost columnCost x * lg (2 * x) / (2 * x) ^ 2)
      atTop (𝓝 (columnCost / 4)) := by
  have hwidth : Tendsto (fun x => lg x / (stripWidth x : ℝ)) atTop (𝓝 1) := by
    simpa using stripWidth_div_lg_tendsto.inv₀ one_ne_zero
  have hleft : Tendsto (fun x => lg x / (stripWidth x : ℝ) + lg x / x) atTop (𝓝 1) := by
    simpa using hwidth.add lg_div_tendsto
  have hmid : Tendsto (fun x => columnCost +
      (fixed + rowCost * stripWidth x) * (2 : ℝ) ^ stripWidth x / x) atTop (𝓝 columnCost) := by
    simpa using (strip_overhead_tendsto fixed rowCost hf hr).const_add columnCost
  have hright : Tendsto (fun x => 1 + (lg x)⁻¹) atTop (𝓝 1) := by
    simpa using inv_lg_tendsto.const_add (1 : ℝ)
  have hall := ((hleft.mul hmid).mul hright).div_const (4 : ℝ)
  simp only [one_mul, mul_one] at hall
  apply hall.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), lg_tendsto.eventually_gt_atTop (0 : ℝ),
    stripWidth_eventually_pos] with x hx hl hw
  have hw' : (stripWidth x : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hlog : lg (2 * x) = lg x + 1 := by
    unfold lg
    rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num), add_comm]
  dsimp [stageCost]
  rw [hlog]
  field_simp
  ring


/-- Integer strip budgets for a fixed number of stages have the same leading
constant as the real-valued estimate. -/
theorem stageBudget_eventually (stages fixed rowCost columnCost : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth (m : ℝ)
      0 < w ∧
      ((stages * ((m / w + 1) * (columnCost * m + (fixed + rowCost * w) * 2 ^ w)) : ℕ) : ℝ) ≤
        ((stages : ℝ) * columnCost / 4 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have ht :
      Tendsto (fun x : ℝ =>
        (stages : ℝ) * (stageCost fixed rowCost columnCost x * lg (2 * x) / (2 * x) ^ 2))
        atTop (𝓝 ((stages : ℝ) * columnCost / 4)) := by
    simpa [mul_div_assoc] using
      (stageCost_normalized_tendsto fixed rowCost columnCost (by positivity) (by positivity)).const_mul
        (stages : ℝ)
  have hb : ∀ᶠ x : ℝ in atTop,
      (stages : ℝ) * (stageCost fixed rowCost columnCost x * lg (2 * x) / (2 * x) ^ 2) <
        (stages : ℝ) * columnCost / 4 + ε :=
    (tendsto_order.mp ht).2 _ (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually stripWidth_eventually_pos,
    eventually_ge_atTop (1 : ℕ)] with m hbound hw hm
  let w := stripWidth (m : ℝ)
  change 0 < w at hw
  refine ⟨hw, ?_⟩
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hside : 0 < 2 * (m : ℝ) := by positivity
  have hlog : 0 < lg (2 * (m : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  change (stages : ℝ) * (stageCost fixed rowCost columnCost m * lg (2 * (m : ℝ)) /
      (2 * (m : ℝ)) ^ 2) < (stages : ℝ) * columnCost / 4 + ε at hbound
  rw [← mul_div_assoc, ← mul_assoc] at hbound
  have hreal := (le_div_iff₀ hlog).mpr ((div_lt_iff₀ (sq_pos_of_pos hside)).mp hbound).le
  refine le_trans ?_ hreal
  push_cast
  change _ ≤ (stages : ℝ) * stageCost fixed rowCost columnCost m
  change _ ≤ (stages : ℝ) * (((m : ℝ) / (w : ℝ) + 1) *
    ((columnCost : ℝ) * m + ((fixed : ℝ) + rowCost * (w : ℝ)) * (2 : ℝ) ^ w))
  gcongr
  exact Nat.cast_div_le

end Rubik
