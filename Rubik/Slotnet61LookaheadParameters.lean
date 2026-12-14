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

/-- The encoding budget for one block of the lookahead solver. -/
abbrev defaultBits : ℕ := 4194304

/-- At most this many rows per encoding bit, including the rare-branch allowance. -/
abbrev rowsPerBit : ℕ := 15000

def defaultParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨1507312931, 305954, 1507006977, 305954, 10450, 51482970, true⟩
  | 1 => ⟨87234541, 466827, 86767714, 466827, 275506, 51482970, true⟩
  | 2 => ⟨12829053, 768105, 12060948, 768105, 3082404, 51482970, false⟩
  | 3 => ⟨5875220, 1151663, 4723557, 1151663, 10091712, 51482970, false⟩
  | 4 => ⟨4608261, 1499586, 3108675, 1499586, 16753200, 51482970, true⟩
  | 5 => ⟨4223321, 1905736, 2317585, 1905736, 23231222, 51482970, false⟩
  | 6 => ⟨4280120, 1784099, 2496021, 1784099, 21459844, 51482970, false⟩
  | 7 => ⟨4194417, 2084374, 2110043, 2084374, 25583944, 51482970, true⟩
  | 8 => ⟨4194322, 2092024, 2102298, 2092024, 25678420, 51482970, true⟩
  | 9 => ⟨4194567, 2077709, 2116858, 2077709, 25501230, 51482970, true⟩
  | 10 => ⟨4194322, 2091918, 2102404, 2091918, 25677124, 51482970, false⟩
  | 11 => ⟨4194385, 2086285, 2108100, 2086285, 25607598, 51482970, false⟩
  | 12 => ⟨4194326, 2091472, 2102854, 2091472, 25671622, 51482970, true⟩
  | 13 => ⟨4194312, 2093639, 2100673, 2093639, 25698304, 51482970, false⟩
  | 14 => ⟨4194333, 2090640, 2103693, 2090640, 25661372, 51482970, true⟩
  | 15 => ⟨4194342, 2089696, 2104646, 2089696, 25649726, 51482970, false⟩
  | 16 => ⟨4196464, 2042179, 2154285, 2042179, 25053816, 51482970, false⟩
  | 18 => ⟨4194379, 2086711, 2107668, 2086711, 25612866, 51482970, true⟩
  | 19 => ⟨4194325, 2091535, 2102790, 2091535, 25672400, 51482970, false⟩
  | 20 => ⟨4194384, 2086343, 2108041, 2086343, 25608312, 51482970, true⟩
  | 21 => ⟨4194510, 2079940, 2114570, 2079940, 25528958, 51482970, true⟩
  | 23 => ⟨4194479, 2081288, 2113191, 2081288, 25545694, 51482970, true⟩
  | 24 => ⟨62910365696, 1, 4398046511103, 1, 0, 51482970, false⟩
  | 31 => ⟨16206792, 707481, 15499311, 707481, 2752912, 63063000, false⟩
  | 32 => ⟨5869973, 1152476, 4717497, 1152476, 12381408, 63063000, false⟩
  | 33 => ⟨4499024, 1565663, 2933361, 1565663, 21945952, 63063000, false⟩
  | 34 => ⟨4218306, 1921950, 2296356, 1921950, 28732844, 63063000, false⟩
  | 36 => ⟨4194355, 2088536, 2105819, 2088536, 31401568, 63063000, true⟩
  | 37 => ⟨4194895, 2068131, 2126764, 2068131, 31090772, 63063000, false⟩
  | 38 => ⟨4194411, 2084704, 2109707, 2084704, 31343532, 63063000, false⟩
  | 39 => ⟨4194312, 2093648, 2100664, 2093648, 31478740, 63063000, true⟩
  | 41 => ⟨4194462, 2082070, 2112392, 2082070, 31303544, 63063000, true⟩
  | 42 => ⟨4194547, 2078454, 2116093, 2078454, 31248548, 63063000, false⟩
  | 47 => ⟨476099576, 354438, 475745138, 354438, 46948, 63063000, true⟩
  | 48 => ⟨4194326, 2091417, 2102909, 2091417, 31445092, 63063000, true⟩
  | 49 => ⟨4194314, 2093173, 2101141, 2093173, 31471596, 63063000, false⟩
  | 51 => ⟨4194311, 2093914, 2100397, 2093914, 31482760, 63063000, false⟩
  | 54 => ⟨465361530, 355565, 465005965, 355565, 48184, 63063000, true⟩
  | _ => ⟨defaultBits, defaultBits, 1, 1, 0, 1, false⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem defaultEncoding : ∀ i : Fin 61, RoundedEncodingCheck defaultBits (defaultParameters i) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem defaultTail : ∀ i : Fin 61, TailCheck (defaultParameters i) := by
  decide +kernel

instance defaultBudget : BlockBudget where
  bits := defaultBits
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

/-- The leading move coefficient for both parities. -/
noncomputable def moveCoefficient : ℝ := 1347292 / 100000

theorem stage_width_coefficient :
    (widthScore : ℝ) / 4 < moveCoefficient := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : widthScore / 4 < 1347292 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
