module

public import Rubik.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Round the strip width to a multiple of the encoding block length and normalize the move budget. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Filter
open scoped Topology

/-- Compute the width using two integer binary logarithms. Round the first
down and the second up to preserve the bound on the number of settings. -/
def integerWidthUnitFor (b n : ℕ) : ℕ :=
  let l := Nat.log2 n
  (l - 2 * (Nat.log2 (l + 1) + 1)) / b

def integerWidthUnit (n : ℕ) : ℕ := integerWidthUnitFor 176 n

noncomputable def widthUnitFor (b : ℕ) (x : ℝ) : ℕ := integerWidthUnitFor b ⌊x⌋₊

noncomputable def widthUnit (x : ℝ) : ℕ := widthUnitFor 176 x

@[simp] theorem widthUnit_natCast (n : ℕ) : widthUnit (n : ℝ) = integerWidthUnit n := by
  simp [widthUnit, widthUnitFor, integerWidthUnit]

theorem integerWidthUnit_le (n : ℕ) : 176 * integerWidthUnit n ≤ n.log2 := by
  unfold integerWidthUnit integerWidthUnitFor
  rw [Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

noncomputable def denseWidthFor (b : ℕ) (x : ℝ) : ℕ := b * widthUnitFor b x

noncomputable def denseWidth (x : ℝ) : ℕ := 176 * widthUnit x

noncomputable def superWidth (x : ℝ) : ℕ := denseWidth x ^ 2

private theorem log2_floor_bounds {x : ℝ} (hx : 1 ≤ x) :
    (Nat.log2 ⌊x⌋₊ : ℝ) ≤ lg x ∧ lg x < (Nat.log2 ⌊x⌋₊ : ℝ) + 1 := by
  let n := ⌊x⌋₊
  let l := n.log2
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr hx)
  have hfloor : (2 : ℝ) ^ l ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_log2 hn).mp (le_rfl : l ≤ n.log2)
  have hlo : (2 : ℝ) ^ l ≤ x := hfloor.trans (Nat.floor_le (by linarith))
  have hhi : x < (2 : ℝ) ^ (l + 1) := (Nat.lt_floor_add_one x).trans_le (by
    exact_mod_cast ((Nat.log2_lt hn).mp (Nat.lt_succ_self l)))
  have hp : 0 < x := by linarith
  change (l : ℝ) ≤ Real.logb 2 x ∧ Real.logb 2 x < (l : ℝ) + 1
  have h₁ := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have h₂ := Real.logb_lt_logb (b := 2) (by norm_num) hp hhi
  norm_num [Real.logb_pow, Real.logb_self_eq_one] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem width_rounding_aux {x : ℝ} (hx : 2 ≤ x) :
    let l := Nat.log2 ⌊x⌋₊
    let s := Nat.log2 (l + 1) + 1
    let w := l - 2 * s
    w ≤ stripWidth x ∧ stripWidth x ≤ w + 5 := by
  intro l s w
  have hx' : 1 ≤ x := by linarith
  obtain ⟨hl, hL⟩ := log2_floor_bounds hx'
  change (l : ℝ) ≤ lg x at hl
  change lg x < (l : ℝ) + 1 at hL
  have hlg : 1 ≤ lg x := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2) hx
    simpa [lg, Real.logb_self_eq_one] using h
  have hpos : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le l)
  obtain ⟨hSlo, hShi⟩ := log2_floor_bounds hpos
  rw [Nat.floor_natCast] at hSlo hShi
  push_cast at hSlo hShi
  have hs₁ : lg (lg x) ≤ (s : ℝ) := by
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by linarith : 0 < lg x) hL.le
    change ((Nat.log2 (l + 1) + 1 : ℕ) : ℝ) ≥ _
    push_cast
    exact hmono.trans hShi.le
  have hs₂ : (s : ℝ) ≤ lg (lg x) + 2 := by
    have hmul : (l : ℝ) + 1 ≤ 2 * lg x := by linarith
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0 : ℝ) < l + 1) hmul
    rw [Real.logb_mul (by norm_num) (by linarith : lg x ≠ 0)] at hmono
    norm_num [Real.logb_self_eq_one] at hmono
    change lg ((l : ℝ) + 1) ≤ 1 + lg (lg x) at hmono
    change ((Nat.log2 (l + 1) + 1 : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  change w ≤ ⌊lg x - 2 * lg (lg x)⌋₊ ∧ ⌊lg x - 2 * lg (lg x)⌋₊ ≤ w + 5
  have hw : (l : ℝ) - 2 * (s : ℝ) ≤ (w : ℝ) := by
    have hn : l ≤ w + 2 * s := by dsimp [w]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hn)
  constructor
  · by_cases h : 2 * s ≤ l
    · apply Nat.le_floor
      have hcast : (w : ℝ) = (l : ℝ) - 2 * (s : ℝ) := by
        change ((l - 2 * s : ℕ) : ℝ) = _
        rw [Nat.cast_sub h, Nat.cast_mul]
        norm_num
      rw [hcast]
      linarith
    · have hzero : w = 0 := by dsimp [w]; omega
      simp [hzero]
  · apply Nat.floor_le_of_le
    push_cast
    linarith

private theorem denseWidthFor_le (b : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    denseWidthFor b x ≤ stripWidth x := by
  unfold denseWidthFor widthUnitFor integerWidthUnitFor
  rw [Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (width_rounding_aux hx).1

private theorem denseWidthFor_rounding {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 2 ≤ x) :
    (stripWidth x : ℝ) - ((b : ℝ) + 5) ≤ denseWidthFor b x := by
  let l := Nat.log2 ⌊x⌋₊
  let w := l - 2 * (Nat.log2 (l + 1) + 1)
  have hdiv := Nat.div_add_mod w b
  have hmod := Nat.mod_lt w hb
  have hround : stripWidth x ≤ w + 5 := (width_rounding_aux hx).2
  apply sub_le_iff_le_add.mpr
  change (stripWidth x : ℝ) ≤ ((b * (w / b) : ℕ) : ℝ) + ((b : ℝ) + 5)
  exact_mod_cast (show stripWidth x ≤ b * (w / b) + (b + 5) by omega)

private theorem log_tendsto : Tendsto lg atTop atTop :=
  Real.tendsto_logb_atTop (by norm_num)

private theorem log_div_tendsto : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
  Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero

private theorem inv_log_tendsto : Tendsto (fun x => (lg x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp log_tendsto

private theorem width_ratio_tendsto {b : ℕ} (hb : 0 < b) :
    Tendsto (fun x => (denseWidthFor b x : ℝ) / lg x) atTop (𝓝 1) := by
  have hsub : Tendsto (fun x => (stripWidth x : ℝ) / lg x - ((b : ℝ) + 5) * (lg x)⁻¹) atTop (𝓝 1) := by
    simpa using stripWidth_div_lg_tendsto.sub (inv_log_tendsto.const_mul ((b : ℝ) + 5))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub stripWidth_div_lg_tendsto
  · filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ)] with x hx hx₂
    rw [← div_eq_mul_inv, ← sub_div]
    exact div_le_div_of_nonneg_right (denseWidthFor_rounding hb hx₂) hx.le
  · filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ)] with x hx hx₂
    exact div_le_div_of_nonneg_right (by exact_mod_cast denseWidthFor_le b hx₂) hx.le

theorem integerWidthUnit_admissible :
    ∀ᶠ n : ℕ in atTop, 0 < integerWidthUnit n ∧ 176 * integerWidthUnit n ≤ n ∧
      n.log2 + 1 ≤ 2 * (176 * integerWidthUnit n) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hratio := (width_ratio_tendsto (b := 176) (by decide)).comp hcast
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  filter_upwards [(tendsto_order.mp hratio).1 _ hhalf, eventually_ge_atTop (2 : ℕ)] with n hr hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < lg (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hr' : (1 / 2 : ℝ) * lg (n : ℝ) < denseWidth (n : ℝ) := (lt_div_iff₀ hl).mp hr
  have hlog := (log2_floor_bounds (x := (n : ℝ)) (by linarith)).1
  rw [Nat.floor_natCast] at hlog
  have hlt : (n.log2 : ℝ) < 2 * (176 * (integerWidthUnit n : ℝ)) := by
    simp only [denseWidth, Nat.cast_mul, Nat.cast_ofNat, widthUnit_natCast] at hr'
    linarith
  have hbound : n.log2 < 2 * (176 * integerWidthUnit n) := by exact_mod_cast hlt
  have hnLog : n.log2 ≤ n := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self _ _
  exact ⟨by omega, (integerWidthUnit_le n).trans hnLog, hbound⟩

theorem widthUnitFor_tendsto {b : ℕ} (hb : 0 < b) : Tendsto (widthUnitFor b) atTop atTop := by
  have h : Tendsto (fun x => (denseWidthFor b x : ℝ)) atTop atTop := by
    apply (log_tendsto.atTop_mul_pos zero_lt_one (width_ratio_tendsto hb)).congr'
    filter_upwards [log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_div_cancel₀ _ hx.ne'
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (h.atTop_div_const (by exact_mod_cast hb : 0 < (b : ℝ))).congr'
  filter_upwards with x
  simp only [denseWidthFor, Nat.cast_mul]
  field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne']

theorem widthUnit_tendsto : Tendsto widthUnit atTop atTop :=
  widthUnitFor_tendsto (b := 176) (by decide)

private theorem pow_overhead_tendsto (b : ℕ) :
    Tendsto (fun x => (2 : ℝ) ^ denseWidthFor b x * (lg x / x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ inv_log_tendsto
  · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx hl
    positivity
  · filter_upwards [pow_stripWidth_le, eventually_gt_atTop (0 : ℝ),
      log_tendsto.eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ)] with x hp hx hl hx₂
    calc
      _ ≤ (x / (lg x) ^ 2) * (lg x / x) := by
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (denseWidthFor_le b hx₂)).trans hp
      _ = _ := by field_simp

private theorem tail_overhead_tendsto {b : ℕ} (hb : 0 < b) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Tendsto (fun x => lg x * ρ ^ widthUnitFor b x) atTop (𝓝 0) := by
  have hpow := (tendsto_self_mul_const_pow_of_lt_one hρ hρ₁).comp (widthUnitFor_tendsto hb)
  have hw : Tendsto (fun x => lg x / (denseWidthFor b x : ℝ)) atTop (𝓝 1) := by
    simpa using (width_ratio_tendsto hb).inv₀ one_ne_zero
  have h := (hw.const_mul (b : ℝ)).mul hpow
  simp only [mul_one, mul_zero] at h
  apply h.congr'
  filter_upwards [(widthUnitFor_tendsto hb).eventually_gt_atTop 0] with x hx
  have hx' : (widthUnitFor b x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Function.comp_def, denseWidthFor, Nat.cast_mul]
  field_simp [show (b : ℝ) ≠ 0 by exact_mod_cast hb.ne']

private theorem repair_overhead_tendsto :
    Tendsto (fun x => (superWidth x : ℝ) * (lg x / x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (lg x) ^ 3 / x) atTop (𝓝 0) :=
    Real.isLittleO_pow_logb_id_atTop.tendsto_div_nhds_zero
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ)] with x hx hl
    positivity
  · filter_upwards [stripWidth_le_lg, eventually_gt_atTop (0 : ℝ),
      log_tendsto.eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 : ℝ)] with x hw hx hl hx₂
    have hwidth : (denseWidth x : ℝ) ≤ stripWidth x := by exact_mod_cast (denseWidthFor_le 176 hx₂ : denseWidth x ≤ stripWidth x)
    have hle := hwidth.trans hw
    rw [show (superWidth x : ℝ) = (denseWidth x : ℝ) ^ 2 by simp [superWidth],
      show lg x ^ 3 / x = (lg x) ^ 2 * (lg x / x) by ring]
    gcongr

/-- A real upper bound including the linear work and within-strip repairs. -/
noncomputable def realGridBudgetFor (b : ℕ) (ρ coefficient linear x : ℝ) : ℝ :=
  x * (coefficient * (x / (denseWidthFor b x : ℝ)) +
    61 * (808 + 208 * (2 : ℝ) ^ denseWidthFor b x + 208 * x * ρ ^ widthUnitFor b x)) +
    (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) +
    linear * x + 144 * x * superWidth x

/-- The normalized budget tends to one fourth of the sum of reciprocal relative stage widths. -/
theorem realGridBudgetFor_normalized_tendsto {b : ℕ} {ρ : ℝ} (hb : 0 < b)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (coefficient linear : ℝ) :
    Tendsto (fun x => realGridBudgetFor b ρ coefficient linear x * lg (2 * x) / (2 * x) ^ 2)
      atTop (𝓝 (coefficient / 4)) := by
  have hw : Tendsto (fun x => lg x / (denseWidth x : ℝ)) atTop (𝓝 1) := by
    simpa [denseWidth, denseWidthFor, widthUnit] using (width_ratio_tendsto (b := 176) (by decide)).inv₀ one_ne_zero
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
  have hbRatio : Tendsto (fun x => lg x / (denseWidthFor b x : ℝ)) atTop (𝓝 1) := by
    simpa using (width_ratio_tendsto hb).inv₀ one_ne_zero
  have hmain := hbRatio.const_mul (coefficient / 4 : ℝ)
  have hrow := (((log_div_tendsto.const_mul (808 : ℝ)).add
    ((pow_overhead_tendsto b).const_mul (208 : ℝ))).add
      ((tail_overhead_tendsto hb hρ hρ₁).const_mul (208 : ℝ))).const_mul (61 / 4 : ℝ)
  have hpad := ((hW.add log_div_tendsto).mul hconst).const_mul (61 / 4 : ℝ)
  have h := ((((hmain.add hrow).add hpad).add
    (log_div_tendsto.const_mul (linear / 4))).add
      (repair_overhead_tendsto.const_mul (36 : ℝ))).mul hlogFactor
  simp only [mul_one, mul_zero, add_zero, zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_gt_atTop (0 : ℝ),
    widthUnit_tendsto.eventually_gt_atTop 0, (widthUnitFor_tendsto hb).eventually_gt_atTop 0] with x hx hl hu hbu
  have hw' : (denseWidth x : ℝ) ≠ 0 := by
    change (↑(176 * widthUnit x) : ℝ) ≠ 0
    exact_mod_cast (Nat.mul_ne_zero (by decide : 176 ≠ 0) hu.ne')
  have hW' : (superWidth x : ℝ) ≠ 0 := by simpa [superWidth] using pow_ne_zero 2 hw'
  have hbWidth : (denseWidthFor b x : ℝ) ≠ 0 := by
    unfold denseWidthFor
    exact_mod_cast (Nat.mul_ne_zero hb.ne' hbu.ne')
  have hlog : lg (2 * x) = lg x + 1 := by
    unfold lg
    rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num), add_comm]
  dsimp [realGridBudgetFor]
  rw [hlog]
  field_simp
  ring

noncomputable def realGridBudgetOf (coefficient linear x : ℝ) : ℝ :=
  realGridBudgetFor 176 (4095 / 4096) coefficient linear x

theorem realGridBudgetOf_normalized_tendsto (coefficient linear : ℝ) :
    Tendsto (fun x => realGridBudgetOf coefficient linear x * lg (2 * x) / (2 * x) ^ 2)
      atTop (𝓝 (coefficient / 4)) :=
  realGridBudgetFor_normalized_tendsto (by decide) (by norm_num) (by norm_num) coefficient linear

noncomputable def realGridBudget (linear x : ℝ) : ℝ :=
  realGridBudgetOf (2118643350945574951 / 38149543369828800) linear x

theorem realGridBudget_normalized_tendsto (linear : ℝ) :
    Tendsto (fun x => realGridBudget linear x * lg (2 * x) / (2 * x) ^ 2)
      atTop (𝓝 (2118643350945574951 / 152598173479315200)) := by
  convert realGridBudgetOf_normalized_tendsto (2118643350945574951 / 38149543369828800) linear using 1 <;> norm_num [realGridBudget]

end Rubik.Cube.Slotnet61
