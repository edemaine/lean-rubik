module

public import Rubik.SparseRowPatterns
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Block widths, cutoffs and probability bounds for the lookahead schedule.
The probability numerators are the targets of the routing certificate. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

structure BlockParameters where
  width : ℕ
  limit : ℕ
  offWeight : ℕ
  onWeight : ℕ
  numerator : ℕ
  denominator : ℕ
  complement : Bool

def parameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨440503, 502, 440001, 502, 58627, 51482970, false⟩
  | 1 => ⟨10957, 1257, 9700, 1257, 5902423, 51482970, true⟩
  | 2 => ⟨39318, 799, 38519, 799, 1045044, 51482970, false⟩
  | 3 => ⟨5867, 2245, 3622, 2245, 19692640, 51482970, false⟩
  | 4 => ⟨5732, 2421, 3311, 2421, 21742683, 51482970, false⟩
  | 5 => ⟨6788, 1778, 5010, 1778, 13480574, 51482970, true⟩
  | 6 => ⟨5674, 2546, 3128, 2546, 23099710, 51482970, false⟩
  | 7 => ⟨5677, 2538, 3139, 2538, 23014959, 51482970, true⟩
  | 8 => ⟨5665, 2577, 3088, 2577, 23415669, 51482970, false⟩
  | 9 => ⟨5639, 2699, 2940, 2699, 24640447, 51482970, true⟩
  | 10 => ⟨5759, 2377, 3382, 2377, 21245090, 51482970, true⟩
  | 11 => ⟨5672, 2553, 3119, 2553, 23172465, 51482970, true⟩
  | 12 => ⟨5657, 2605, 3052, 2605, 23701491, 51482970, false⟩
  | 13 => ⟨5696, 2491, 3205, 2491, 22507953, 51482970, true⟩
  | 15 => ⟨5651, 2632, 3019, 2632, 23970231, 51482970, false⟩
  | 16 => ⟨5652, 2628, 3024, 2628, 23934664, 51482970, false⟩
  | 17 => ⟨5634, 2750, 2884, 2750, 25126163, 51482970, false⟩
  | 18 => ⟨5739, 2408, 3331, 2408, 21595495, 51482970, true⟩
  | 19 => ⟨5665, 2576, 3089, 2576, 23401267, 51482970, false⟩
  | 20 => ⟨5657, 2603, 3054, 2603, 23688370, 51482970, false⟩
  | 22 => ⟨5663, 2583, 3080, 2583, 23481592, 51482970, true⟩
  | 24 => ⟨5767168, 65, 262144, 1, 574, 51482970, true⟩
  | 25 => ⟨5636, 2723, 2913, 2723, 24870817, 51482970, true⟩
  | 26 => ⟨5672, 2555, 3117, 2555, 23183142, 51482970, false⟩
  | 28 => ⟨5725, 2433, 3292, 2433, 21873829, 51482970, true⟩
  | 31 => ⟨12328, 1186, 11142, 1186, 6062392, 63063000, false⟩
  | 32 => ⟨7157, 1683, 5474, 1683, 14823472, 63063000, false⟩
  | 33 => ⟨5688, 2511, 3177, 2511, 27834840, 63063000, false⟩
  | 34 => ⟨5899, 2213, 3686, 2213, 23655196, 63063000, true⟩
  | 35 => ⟨5658, 2603, 3055, 2603, 29002968, 63063000, false⟩
  | 36 => ⟨5673, 2550, 3123, 2550, 28337264, 63063000, true⟩
  | 41 => ⟨5637, 2718, 2919, 2718, 30402820, 63063000, false⟩
  | 47 => ⟨126802, 617, 126185, 617, 306852, 63063000, false⟩
  | 48 => ⟨5633, 2769, 2864, 2769, 30990460, 63063000, false⟩
  | 50 => ⟨5635, 2740, 2895, 2740, 30657788, 63063000, false⟩
  | 54 => ⟨138376, 607, 137769, 607, 276628, 63063000, false⟩
  | 58 => ⟨5634, 2749, 2885, 2749, 30760064, 63063000, false⟩
  | _ => ⟨5632, 5632, 1, 1, 0, 1, false⟩

def blockWidth (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).width * unit

def blockLimit (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).limit * unit

noncomputable def rate (stage : Fin 61) : ℝ :=
  ((parameters stage).numerator : ℝ) / (parameters stage).denominator

private def EncodingCheck (p : BlockParameters) : Prop :=
  p.limit ≤ p.width ∧ p.onWeight ≤ p.offWeight ∧ 0 < p.onWeight ∧
    (p.offWeight + p.onWeight) ^ p.width ≤
      2 ^ 5632 * (p.offWeight ^ (p.width - p.limit) * p.onWeight ^ p.limit)

-- Store an upper bound as its numerator over a common power-of-two denominator.
-- Rounding each product upward keeps the numbers small even for wide blocks.
private def scale : ℕ := 2 ^ 48

private def roundDiv (a b : ℕ) : ℕ := a / b + if a % b = 0 then 0 else 1

private theorem le_roundDiv_mul (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ roundDiv a b * b := by
  rw [roundDiv, Nat.add_mul]
  have h := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at h
  have hm := Nat.mod_lt a hb
  split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega

private theorem le_roundRatio (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ (roundDiv (a * scale) b : ℝ) / scale := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  apply (div_le_div_iff₀ hb' hs).mpr
  exact_mod_cast le_roundDiv_mul (a * scale) hb

private def roundMul (a b : ℕ) : ℕ := roundDiv (a * b) scale

private theorem roundMul_le (a b : ℕ) :
    ((a : ℝ) / scale) * ((b : ℝ) / scale) ≤ (roundMul a b : ℝ) / scale := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have h : (a : ℝ) * b ≤ (roundMul a b : ℝ) * scale := by
    exact_mod_cast le_roundDiv_mul (a * b) (by decide : 0 < scale)
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hs hs) hs).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hs.le

private def roundPow (a n : ℕ) : ℕ :=
  if n = 0 then scale
  else
    let half := roundPow a (n / 2)
    let square := roundMul half half
    if n % 2 = 0 then square else roundMul square a
termination_by n
decreasing_by omega

private theorem roundPow_le {a : ℕ} {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ (a : ℝ) / scale) (n : ℕ) :
    x ^ n ≤ (roundPow a n : ℝ) / scale := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [roundPow]
    by_cases hz : n = 0
    · simp [hz, show (scale : ℝ) ≠ 0 by norm_num [scale]]
    rw [ite_eq_right hz]
    let half := roundPow a (n / 2)
    have hhalf := ih (n / 2) (by omega)
    have hsq : x ^ (n / 2) * x ^ (n / 2) ≤ (roundMul half half : ℝ) / scale :=
      (mul_le_mul hhalf hhalf (pow_nonneg hx _) (by positivity)).trans (roundMul_le half half)
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he]
      rw [← pow_add] at hsq
      exact (by simpa only [show n / 2 + n / 2 = n by omega] using hsq)
    · rw [ite_eq_right he]
      have hp : x ^ n = (x ^ (n / 2) * x ^ (n / 2)) * x := by
        rw [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]
      rw [hp]
      exact (mul_le_mul hsq ha hx (by positivity)).trans (roundMul_le _ _)

private def RoundedEncodingCheck (p : BlockParameters) : Prop :=
  p.limit ≤ p.width ∧ p.onWeight ≤ p.offWeight ∧ 0 < p.onWeight ∧
    roundMul (roundPow (roundDiv ((p.offWeight + p.onWeight) * scale) p.offWeight) p.width)
        (roundPow (roundDiv (p.offWeight * scale) p.onWeight) p.limit) ≤ 2 ^ 5632 * scale

private instance (p : BlockParameters) : Decidable (RoundedEncodingCheck p) := by
  unfold RoundedEncodingCheck
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem roundedEncodingChecked : ∀ i : Fin 61, RoundedEncodingCheck (parameters i) := by
  decide +kernel

private theorem encoding_of_rounded (p : BlockParameters) (h : RoundedEncodingCheck p) :
    EncodingCheck p := by
  obtain ⟨hlim, hweight, hon, hcheck⟩ := h
  refine ⟨hlim, hweight, hon, ?_⟩
  have hoff : 0 < p.offWeight := hon.trans_le hweight
  let a : ℝ := p.offWeight
  let b : ℝ := p.onWeight
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast hoff
  have hb : 0 < b := by dsimp only [b]; exact_mod_cast hon
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hw := roundPow_le (by positivity) (le_roundRatio (p.offWeight + p.onWeight) hoff) p.width
  have hk := roundPow_le (by positivity) (le_roundRatio p.offWeight hon) p.limit
  push_cast at hw
  have hle := (mul_le_mul hw hk (by positivity) (by positivity)).trans (roundMul_le _ _)
  have hbound : ((a + b) / a) ^ p.width * (a / b) ^ p.limit ≤ (2 : ℝ) ^ 5632 := by
    apply hle.trans
    apply (div_le_iff₀ hs).mpr
    exact_mod_cast hcheck
  have hfactor : (a + b) ^ p.width =
      (((a + b) / a) ^ p.width * (a / b) ^ p.limit) *
        (a ^ (p.width - p.limit) * b ^ p.limit) := by
    rw [div_pow, div_pow, show a ^ p.width = a ^ (p.width - p.limit) * a ^ p.limit by
      rw [← pow_add, Nat.sub_add_cancel hlim]]
    field_simp
  have hh := (le_of_eq hfactor).trans (mul_le_mul_of_nonneg_right hbound (by positivity))
  dsimp only [a, b] at hh
  exact_mod_cast hh

private theorem encodingChecked (i : Fin 61) : EncodingCheck (parameters i) :=
  encoding_of_rounded _ (roundedEncodingChecked i)

theorem pattern_count_le (stage : Fin 61) (unit rows : ℕ)
    (hrows : rows ≤ blockWidth stage unit) :
    (SparseRowPatterns.patterns rows (blockLimit stage unit)).card ≤ 2 ^ (5632 * unit) := by
  let p := parameters stage
  obtain ⟨hlimit, hweights, hon, hblock⟩ := encodingChecked stage
  have hfull := SparseRowPatterns.card_le_of_ratio_block_bound p.width p.limit
    5632 p.offWeight p.onWeight unit hlimit hweights hon hblock
  apply le_trans _ hfull
  simp only [SparseRowPatterns.patterns_card]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.choose_le_choose i hrows

theorem width_positive (i : Fin 61) {u : ℕ} (hu : 0 < u) : 0 < blockWidth i u :=
  Nat.mul_pos ((by decide : ∀ i : Fin 61, 0 < (parameters i).width) i) hu

theorem denominator_positive (i : Fin 61) : 0 < (parameters i).denominator :=
  (by decide : ∀ i : Fin 61, 0 < (parameters i).denominator) i

/-- Sum of reciprocal relative block widths over all 61 stages. -/
def widthScore : ℚ := ∑ i : Fin 61, 5632 / (blockWidth i 1 : ℚ)

theorem widthScore_nonneg : 0 ≤ (widthScore : ℝ) := by
  exact_mod_cast (by decide +kernel : 0 ≤ widthScore)

theorem stage_width_cost :
    (∑ i : Fin 61, 5632 / (blockWidth i 1 : ℚ)) = widthScore := rfl

theorem stage_width_cost_real :
    (∑ i : Fin 61, 5632 / (blockWidth i 1 : ℝ)) =
      (widthScore : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) stage_width_cost
  push_cast at h
  exact h

theorem stage_width_coefficient :
    (∑ i : Fin 61, 5632 / (blockWidth i 1 : ℝ)) / 4 < 136427 / 10000 := by
  rw [stage_width_cost_real]
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : widthScore / 4 < 136427 / 10000)
  push_cast at h
  exact h

private def TailCheck (p : BlockParameters) : Prop :=
  (p.width : ℚ) * (p.numerator / (65536 * (p.denominator : ℚ))) + 1 / 1099511627775 ≤
    p.limit * (2 / 131073)

private instance (p : BlockParameters) : Decidable (TailCheck p) := by
  unfold TailCheck
  infer_instance

private theorem tailChecked : ∀ i : Fin 61, TailCheck (parameters i) := by
  decide +kernel

-- Bound the logarithm of the numerator above and that of the tilt below.
-- This reduces each tail check to small rational products, even for wide blocks.
private theorem decay_of_linear_log_bound (x : ℝ) (w k : ℕ) (hx : 0 ≤ x)
    (h : w * x + 1 / 1099511627775 ≤ k * (2 / 131073)) :
    (1 + x) ^ w / (65537 / 65536 : ℝ) ^ k ≤ 1099511627775 / 1099511627776 := by
  have hnum : Real.log (1 + x) ≤ x := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
  have hden : (2 / 131073 : ℝ) ≤ Real.log (65537 / 65536) := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 65536 by norm_num) using 1 <;> norm_num
  have hdecay := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1099511627776 / 1099511627775) by norm_num)
  rw [show (1099511627776 / 1099511627775 : ℝ) = (1099511627775 / 1099511627776 : ℝ)⁻¹ by norm_num,
    Real.log_inv] at hdecay
  have hr : -Real.log (1099511627775 / 1099511627776) ≤ 1 / 1099511627775 :=
    hdecay.trans_eq (by norm_num)
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [h, hr, mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg k)]

private theorem one_block_decay (stage : Fin 61) :
    (1 + rate stage / 65536) ^ blockWidth stage 1 /
      (65537 / 65536 : ℝ) ^ blockLimit stage 1 ≤ 1099511627775 / 1099511627776 := by
  apply decay_of_linear_log_bound _ _ _ (by unfold rate; positivity)
  have h := tailChecked stage
  unfold TailCheck at h
  have h := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h
  simpa only [blockWidth, blockLimit, Nat.mul_one, rate, div_div, mul_comm (65536 : ℝ)] using h

theorem rarity_decay (stage : Fin 61) (u rows : ℕ) (h : rows ≤ blockWidth stage u) :
    (1 + ((65537 / 65536 : ℝ) - 1) * rate stage) ^ rows /
      (65537 / 65536 : ℝ) ^ blockLimit stage u ≤ (1099511627775 / 1099511627776 : ℝ) ^ u := by
  have hp : 0 ≤ rate stage := by unfold rate; positivity
  have hbase : (1 : ℝ) + (65537 / 65536 - 1) * rate stage = 1 + rate stage / 65536 := by ring
  rw [hbase]
  calc
    _ ≤ (1 + rate stage / 65536) ^ blockWidth stage u /
        (65537 / 65536 : ℝ) ^ blockLimit stage u :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) (by positivity)
    _ = ((1 + rate stage / 65536) ^ blockWidth stage 1 /
        (65537 / 65536 : ℝ) ^ blockLimit stage 1) ^ u := by
      simp only [blockWidth, blockLimit, Nat.mul_one, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_block_decay stage) _

end Rubik.Cube.Slotnet61.Lookahead
