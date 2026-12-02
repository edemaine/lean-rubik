module

public import Rubik.SparseRowPatterns
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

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

def EncodingCheck (b : Nat) (p : BlockParameters) : Prop :=
  p.limit ≤ p.width ∧ p.onWeight ≤ p.offWeight ∧ 0 < p.onWeight ∧
    (p.offWeight + p.onWeight) ^ p.width ≤
      2 ^ b * (p.offWeight ^ (p.width - p.limit) * p.onWeight ^ p.limit)

-- Store an upper bound as its numerator over a common power-of-two denominator.
-- Rounding each product upward keeps the numbers small even for wide blocks.
def scale : ℕ := 2 ^ 80

def roundDiv (a b : ℕ) : ℕ := a / b + if a % b = 0 then 0 else 1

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

def roundMul (a b : ℕ) : ℕ := roundDiv (a * b) scale

private theorem roundMul_le (a b : ℕ) :
    ((a : ℝ) / scale) * ((b : ℝ) / scale) ≤ (roundMul a b : ℝ) / scale := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have h : (a : ℝ) * b ≤ (roundMul a b : ℝ) * scale := by
    exact_mod_cast le_roundDiv_mul (a * b) (by decide : 0 < scale)
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hs hs) hs).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h hs.le

def roundPow (a n : ℕ) : ℕ :=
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

def RoundedEncodingCheck (b : Nat) (p : BlockParameters) : Prop :=
  p.limit ≤ p.width ∧ p.onWeight ≤ p.offWeight ∧ 0 < p.onWeight ∧
    roundMul (roundPow (roundDiv ((p.offWeight + p.onWeight) * scale) p.offWeight) p.width)
        (roundPow (roundDiv (p.offWeight * scale) p.onWeight) p.limit) ≤ 2 ^ b * scale

instance (b : Nat) (p : BlockParameters) : Decidable (RoundedEncodingCheck b p) := by
  unfold RoundedEncodingCheck
  infer_instance

theorem encoding_of_rounded {bits : Nat} (p : BlockParameters) (h : RoundedEncodingCheck bits p) :
    EncodingCheck bits p := by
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
  have hbound : ((a + b) / a) ^ p.width * (a / b) ^ p.limit ≤ (2 : ℝ) ^ bits := by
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

def TailCheck (p : BlockParameters) : Prop :=
  (p.width : ℚ) * (p.numerator / (16777216 * (p.denominator : ℚ))) + 1 / 72057594037927935 ≤
    p.limit * (2 / 33554433)

instance (p : BlockParameters) : Decidable (TailCheck p) := by
  unfold TailCheck
  infer_instance

/-- Finite encoding and tail estimates for a choice of block sizes. -/
class BlockBudget where
  bits : Nat
  bits_pos : 0 < bits
  stages : Fin 61 → BlockParameters
  width_pos : ∀ i, 0 < (stages i).width
  denominator_pos : ∀ i, 0 < (stages i).denominator
  encodes : ∀ i, EncodingCheck bits (stages i)
  tail : ∀ i, TailCheck (stages i)

def defaultParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨7076263, 8027, 7068236, 8027, 58400, 51482970, false⟩
  | 1 => ⟨175092, 20126, 154966, 20126, 5917434, 51482970, true⟩
  | 2 => ⟨629165, 12783, 616382, 12783, 1046000, 51482970, false⟩
  | 3 => ⟨95246, 34686, 60560, 34686, 18748267, 51482970, false⟩
  | 4 => ⟨92227, 37913, 54314, 37913, 21163311, 51482970, false⟩
  | 5 => ⟨108410, 28509, 79901, 28509, 13538676, 51482970, true⟩
  | 6 => ⟨90917, 40426, 50491, 40426, 22891407, 51482970, false⟩
  | 7 => ⟨90926, 40400, 50526, 40400, 22874552, 51482970, true⟩
  | 8 => ⟨90823, 40685, 50138, 40685, 23061894, 51482970, false⟩
  | 9 => ⟨90239, 43126, 47113, 43126, 24603916, 51482970, true⟩
  | 10 => ⟨92552, 37456, 55096, 37456, 20834974, 51482970, true⟩
  | 11 => ⟨90863, 40572, 50291, 40572, 22987772, 51482970, true⟩
  | 12 => ⟨90545, 41587, 48958, 41587, 23645879, 51482970, false⟩
  | 13 => ⟨91274, 39583, 51691, 39583, 22326254, 51482970, true⟩
  | 14 => ⟨90126, 44397, 45729, 44397, 25360746, 51482970, false⟩
  | 15 => ⟨90371, 42335, 48036, 42335, 24117132, 51482970, false⟩
  | 16 => ⟨90425, 42078, 48347, 42078, 23956798, 51482970, false⟩
  | 17 => ⟨90155, 43914, 46241, 43914, 25076716, 51482970, false⟩
  | 18 => ⟨91767, 38642, 53125, 38642, 21678575, 51482970, true⟩
  | 19 => ⟨90680, 41117, 49563, 41117, 23343873, 51482970, false⟩
  | 20 => ⟨90472, 41875, 48597, 41875, 23828787, 51482970, false⟩
  | 22 => ⟨90587, 41431, 49156, 41431, 23545780, 51482970, true⟩
  | 23 => ⟨90114, 44799, 45315, 44799, 25593908, 51482970, true⟩
  | 24 => ⟨1316981791, 4605, 1316977186, 4605, 180, 51482970, true⟩
  | 25 => ⟨90113, 44847, 45266, 44847, 25621489, 51482970, true⟩
  | 26 => ⟨90124, 44432, 45692, 44432, 25381247, 51482970, false⟩
  | 27 => ⟨90115, 44728, 45387, 44728, 25553196, 51482970, false⟩
  | 28 => ⟨90113, 44837, 45276, 44837, 25615866, 51482970, false⟩
  | 31 => ⟨195088, 19074, 176014, 19074, 6165724, 63063000, false⟩
  | 32 => ⟨114796, 26865, 87931, 26865, 14758208, 63063000, false⟩
  | 33 => ⟨91323, 39477, 51846, 39477, 27260596, 63063000, false⟩
  | 34 => ⟨93362, 36467, 56895, 36467, 24632032, 63063000, true⟩
  | 35 => ⟨90732, 40952, 49780, 40952, 28463488, 63063000, false⟩
  | 36 => ⟨91043, 40107, 50936, 40107, 27780644, 63063000, true⟩
  | 37 => ⟨90121, 44527, 45594, 44527, 31157748, 63063000, false⟩
  | 38 => ⟨90202, 43422, 46780, 43422, 30357200, 63063000, false⟩
  | 39 => ⟨90489, 41807, 48682, 41807, 29135428, 63063000, false⟩
  | 41 => ⟨90128, 44338, 45790, 44338, 31023280, 63063000, true⟩
  | 42 => ⟨90495, 41779, 48716, 41779, 29114284, 63063000, true⟩
  | 43 => ⟨90113, 44852, 45261, 44852, 31387960, 63063000, false⟩
  | 45 => ⟨90119, 44582, 45537, 44582, 31196780, 63063000, false⟩
  | 46 => ⟨90416, 42120, 48296, 42120, 29377548, 63063000, false⟩
  | 47 => ⟨2002256, 9904, 1992352, 9904, 311936, 63063000, false⟩
  | 48 => ⟨90142, 44097, 46045, 44097, 30850008, 63063000, false⟩
  | 49 => ⟨90119, 44590, 45529, 44590, 31202428, 63063000, true⟩
  | 50 => ⟨90173, 43697, 46476, 43697, 30559696, 63063000, false⟩
  | 51 => ⟨90113, 44873, 45240, 44873, 31402464, 63063000, false⟩
  | 54 => ⟨2144461, 9777, 2134684, 9777, 287516, 63063000, false⟩
  | 55 => ⟨90120, 44557, 45563, 44557, 31179388, 63063000, false⟩
  | 56 => ⟨90123, 44464, 45659, 44464, 31113284, 63063000, false⟩
  | 58 => ⟨90162, 43827, 46335, 43827, 30653896, 63063000, false⟩
  | _ => ⟨90112, 90112, 1, 1, 0, 1, false⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem defaultEncoding : ∀ i : Fin 61, RoundedEncodingCheck 90112 (defaultParameters i) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem defaultTail : ∀ i : Fin 61, TailCheck (defaultParameters i) := by
  decide +kernel

instance defaultBudget : BlockBudget where
  bits := 90112
  bits_pos := by decide
  stages := defaultParameters
  width_pos := by decide
  denominator_pos := by decide
  encodes i := encoding_of_rounded _ (defaultEncoding i)
  tail := defaultTail

section

set_option linter.concreteInstances false

variable [BlockBudget]

def parameters (i : Fin 61) : BlockParameters := BlockBudget.stages i

def blockWidth (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).width * unit

def blockLimit (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).limit * unit

noncomputable def rate (stage : Fin 61) : ℝ :=
  ((parameters stage).numerator : ℝ) / (parameters stage).denominator

theorem pattern_count_le (stage : Fin 61) (unit rows : ℕ)
    (hrows : rows ≤ blockWidth stage unit) :
    (SparseRowPatterns.patterns rows (blockLimit stage unit)).card ≤ 2 ^ (BlockBudget.bits * unit) := by
  let p := parameters stage
  obtain ⟨hlimit, hweights, hon, hblock⟩ := BlockBudget.encodes stage
  have hfull := SparseRowPatterns.card_le_of_ratio_block_bound p.width p.limit
    BlockBudget.bits p.offWeight p.onWeight unit hlimit hweights hon hblock
  apply le_trans _ hfull
  simp only [SparseRowPatterns.patterns_card]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.choose_le_choose i hrows

theorem width_positive (i : Fin 61) {u : ℕ} (hu : 0 < u) : 0 < blockWidth i u :=
  Nat.mul_pos (BlockBudget.width_pos i) hu

theorem denominator_positive (i : Fin 61) : 0 < (parameters i).denominator :=
  BlockBudget.denominator_pos i

/-- Sum of reciprocal relative block widths over all 61 stages. -/
def widthScore : ℚ := ∑ i : Fin 61, BlockBudget.bits / (blockWidth i 1 : ℚ)

theorem widthScore_nonneg : 0 ≤ (widthScore : ℝ) := by
  rw [widthScore, Rat.cast_sum]
  positivity

theorem stage_width_cost :
    (∑ i : Fin 61, BlockBudget.bits / (blockWidth i 1 : ℚ)) = widthScore := rfl

theorem stage_width_cost_real :
    (∑ i : Fin 61, BlockBudget.bits / (blockWidth i 1 : ℝ)) =
      (widthScore : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) stage_width_cost
  push_cast at h
  exact h

-- Bound the logarithm of the numerator above and that of the tilt below.
-- This reduces each tail check to small rational products, even for wide blocks.
omit [BlockBudget] in
private theorem decay_of_linear_log_bound (x : ℝ) (w k : ℕ) (hx : 0 ≤ x)
    (h : w * x + 1 / 72057594037927935 ≤ k * (2 / 33554433)) :
    (1 + x) ^ w / (16777217 / 16777216 : ℝ) ^ k ≤ 72057594037927935 / 72057594037927936 := by
  have hnum : Real.log (1 + x) ≤ x := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
  have hden : (2 / 33554433 : ℝ) ≤ Real.log (16777217 / 16777216) := by
    convert Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / 16777216 by norm_num) using 1 <;> norm_num
  have hdecay := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (72057594037927936 / 72057594037927935) by norm_num)
  rw [show (72057594037927936 / 72057594037927935 : ℝ) = (72057594037927935 / 72057594037927936 : ℝ)⁻¹ by norm_num,
    Real.log_inv] at hdecay
  have hr : -Real.log (72057594037927935 / 72057594037927936) ≤ 1 / 72057594037927935 :=
    hdecay.trans_eq (by norm_num)
  apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [h, hr, mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg k)]

private theorem one_block_decay (stage : Fin 61) :
    (1 + rate stage / 16777216) ^ blockWidth stage 1 /
      (16777217 / 16777216 : ℝ) ^ blockLimit stage 1 ≤ 72057594037927935 / 72057594037927936 := by
  apply decay_of_linear_log_bound _ _ _ (by unfold rate; positivity)
  have h := BlockBudget.tail stage
  unfold TailCheck at h
  have h := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h
  simpa only [parameters, blockWidth, blockLimit, Nat.mul_one, rate, div_div, mul_comm (16777216 : ℝ)] using h

theorem rarity_decay (stage : Fin 61) (u rows : ℕ) (h : rows ≤ blockWidth stage u) :
    (1 + ((16777217 / 16777216 : ℝ) - 1) * rate stage) ^ rows /
      (16777217 / 16777216 : ℝ) ^ blockLimit stage u ≤ (72057594037927935 / 72057594037927936 : ℝ) ^ u := by
  have hp : 0 ≤ rate stage := by unfold rate; positivity
  have hbase : (1 : ℝ) + (16777217 / 16777216 - 1) * rate stage = 1 + rate stage / 16777216 := by ring
  rw [hbase]
  calc
    _ ≤ (1 + rate stage / 16777216) ^ blockWidth stage u /
        (16777217 / 16777216 : ℝ) ^ blockLimit stage u :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) (by positivity)
    _ = ((1 + rate stage / 16777216) ^ blockWidth stage 1 /
        (16777217 / 16777216 : ℝ) ^ blockLimit stage 1) ^ u := by
      simp only [blockWidth, blockLimit, Nat.mul_one, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_block_decay stage) _

end

theorem stage_width_coefficient :
    (widthScore : ℝ) / 4 < 1363975 / 100000 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : widthScore / 4 < 1363975 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
