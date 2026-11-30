module

public import Rubik.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Round the strip width to a multiple of 176 and normalize the move budget. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Filter
open scoped Topology

noncomputable def widthUnit (x : ℝ) : ℕ := stripWidth x / 176

noncomputable def denseWidth (x : ℝ) : ℕ := 176 * widthUnit x

noncomputable def superWidth (x : ℝ) : ℕ := denseWidth x ^ 2

private theorem denseWidth_le (x : ℝ) : denseWidth x ≤ stripWidth x := by
  unfold denseWidth widthUnit
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

private theorem denseWidth_rounding (x : ℝ) :
    (stripWidth x : ℝ) - 176 ≤ denseWidth x := by
  have h := Nat.div_add_mod (stripWidth x) 176
  have hr := Nat.mod_lt (stripWidth x) (by decide : 0 < 176)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show stripWidth x ≤ denseWidth x + 176 by unfold denseWidth widthUnit; omega)

private theorem log_tendsto : Tendsto lg atTop atTop :=
  Real.tendsto_logb_atTop (by norm_num)

private theorem log_div_tendsto : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
  Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero

private theorem inv_log_tendsto : Tendsto (fun x => (lg x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp log_tendsto

private theorem width_ratio_tendsto :
    Tendsto (fun x => (denseWidth x : ℝ) / lg x) atTop (𝓝 1) := by
  have hsub : Tendsto (fun x => (stripWidth x : ℝ) / lg x - 176 * (lg x)⁻¹) atTop (𝓝 1) := by
    simpa using stripWidth_div_lg_tendsto.sub (inv_log_tendsto.const_mul (176 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub stripWidth_div_lg_tendsto
  · filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← div_eq_mul_inv, ← sub_div]
    exact div_le_div_of_nonneg_right (denseWidth_rounding x) hx.le
  · filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_le_div_of_nonneg_right (by exact_mod_cast denseWidth_le x) hx.le

theorem widthUnit_tendsto : Tendsto widthUnit atTop atTop := by
  have h : Tendsto (fun x => (denseWidth x : ℝ)) atTop atTop := by
    apply (log_tendsto.atTop_mul_pos zero_lt_one width_ratio_tendsto).congr'
    filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_div_cancel₀ _ hx.ne'
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (h.atTop_div_const (by norm_num : 0 < (176 : ℝ))).congr'
  filter_upwards with x
  simp only [denseWidth, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem pow_overhead_tendsto :
    Tendsto (fun x => (2 : ℝ) ^ denseWidth x * (lg x / x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ inv_log_tendsto
  · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx hl
    positivity
  · filter_upwards [pow_stripWidth_le, eventually_gt_atTop (0 : ℝ),
      log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hp hx hl
    calc
      _ ≤ (x / (lg x) ^ 2) * (lg x / x) := by
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (denseWidth_le x)).trans hp
      _ = _ := by field_simp

private theorem tail_overhead_tendsto :
    Tendsto (fun x => lg x * (15 / 16 : ℝ) ^ widthUnit x) atTop (𝓝 0) := by
  have hpow := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 15 / 16) (by norm_num : (15 / 16 : ℝ) < 1)).comp widthUnit_tendsto
  have hw : Tendsto (fun x => lg x / (denseWidth x : ℝ)) atTop (𝓝 1) := by
    simpa using width_ratio_tendsto.inv₀ one_ne_zero
  have h := (hw.const_mul (176 : ℝ)).mul hpow
  simp only [mul_one, mul_zero] at h
  apply h.congr'
  filter_upwards [widthUnit_tendsto.eventually_gt_atTop 0] with x hx
  have hx' : (widthUnit x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Function.comp_def, denseWidth, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem repair_overhead_tendsto :
    Tendsto (fun x => (superWidth x : ℝ) * (lg x / x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (lg x) ^ 3 / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_logb_id_atTop.tendsto_div_nhds_zero
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx hl
    positivity
  · filter_upwards [stripWidth_le_lg, eventually_gt_atTop (0 : ℝ),
      log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hw hx hl
    have hwidth : (denseWidth x : ℝ) ≤ stripWidth x := by exact_mod_cast denseWidth_le x
    have hle := hwidth.trans hw
    rw [show (superWidth x : ℝ) = (denseWidth x : ℝ) ^ 2 by simp [superWidth],
      show lg x ^ 3 / x = (lg x) ^ 2 * (lg x / x) by ring]
    gcongr

/-- A real upper bound including the linear work and within-strip repairs. -/
noncomputable def realGridBudget (linear x : ℝ) : ℝ :=
  x * ((3743 / 64) * (x / (denseWidth x : ℝ)) +
    61 * (808 + 64 * (2 : ℝ) ^ denseWidth x + 64 * x * (15 / 16 : ℝ) ^ widthUnit x)) +
    (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
    linear * x + 144 * x * superWidth x

/-- The three sparse choices reduce the leading move coefficient to 3743/256. -/
theorem realGridBudget_normalized_tendsto (linear : ℝ) :
    Tendsto (fun x => realGridBudget linear x * lg (2 * x) / (2 * x) ^ 2)
      atTop (𝓝 (3743 / 256)) := by
  have hw : Tendsto (fun x => lg x / (denseWidth x : ℝ)) atTop (𝓝 1) := by
    simpa using width_ratio_tendsto.inv₀ one_ne_zero
  have hW : Tendsto (fun x => lg x / (superWidth x : ℝ)) atTop (𝓝 0) := by
    have h := (hw.mul hw).mul inv_log_tendsto
    simp only [one_mul, mul_zero] at h
    apply h.congr'
    filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [superWidth, Nat.cast_pow]
    simp only [div_eq_mul_inv]
    calc
      _ = (lg x * (lg x)⁻¹) * (lg x * ((denseWidth x : ℝ)⁻¹ * (denseWidth x : ℝ)⁻¹)) := by ring
      _ = _ := by simp [hx.ne', pow_two]
  have hconst : Tendsto (fun x : ℝ => 4 + 404 / x) atTop (𝓝 4) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_inv_atTop_zero.const_mul (404 : ℝ)).const_add (4 : ℝ)
  have hlogFactor : Tendsto (fun x => 1 + (lg x)⁻¹) atTop (𝓝 1) := by
    simpa using inv_log_tendsto.const_add (1 : ℝ)
  have hmain := hw.const_mul (3743 / 256 : ℝ)
  have hrow := (((log_div_tendsto.const_mul (808 : ℝ)).add
    (pow_overhead_tendsto.const_mul (64 : ℝ))).add
      (tail_overhead_tendsto.const_mul (64 : ℝ))).const_mul (61 / 4 : ℝ)
  have hpad := ((hW.add log_div_tendsto).mul hconst).const_mul (61 / 4 : ℝ)
  have h := ((((hmain.add hrow).add hpad).add
    (log_div_tendsto.const_mul (linear / 4))).add
      (repair_overhead_tendsto.const_mul (36 : ℝ))).mul hlogFactor
  simp only [mul_one, mul_zero, add_zero, zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ),
    widthUnit_tendsto.eventually_gt_atTop 0] with x hx hl hu
  have hw' : (denseWidth x : ℝ) ≠ 0 := by
    unfold denseWidth
    exact_mod_cast (Nat.mul_ne_zero (by decide : 176 ≠ 0) hu.ne')
  have hW' : (superWidth x : ℝ) ≠ 0 := by simpa [superWidth] using pow_ne_zero 2 hw'
  have hlog : lg (2 * x) = lg x + 1 := by
    unfold lg
    rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num), add_comm]
  dsimp [realGridBudget]
  rw [hlog]
  field_simp
  ring

end Rubik.Cube.Slotnet61
