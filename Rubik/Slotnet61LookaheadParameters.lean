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
abbrev defaultBits : ℕ := 1763634

/-- At most this many rows per encoding bit, including the rare-branch allowance. -/
abbrev rowsPerBit : ℕ := 15000

def defaultParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨398122866, 136118, 397986748, 136118, 17602, 51482970, true⟩
  | 1 => ⟨26726924, 209082, 26517842, 209082, 402746, 51482970, true⟩
  | 2 => ⟨4790410, 338203, 4452207, 338203, 3634698, 51482970, true⟩
  | 3 => ⟨2385708, 498219, 1887489, 498219, 10751418, 51482970, false⟩
  | 4 => ⟨1911922, 645340, 1266582, 645340, 17377284, 51482970, true⟩
  | 5 => ⟨1787831, 771662, 1016169, 771662, 22221016, 51482970, false⟩
  | 6 => ⟨1827258, 713711, 1113547, 713711, 20108788, 51482970, false⟩
  | 7 => ⟨1767661, 834172, 933489, 834172, 24295180, 51482970, true⟩
  | 8 => ⟨1764461, 859742, 904719, 859742, 25085294, 51482970, false⟩
  | 9 => ⟨1763816, 871352, 892464, 871352, 25433370, 51482970, true⟩
  | 11 => ⟨1763682, 876381, 887301, 876381, 25582084, 51482970, false⟩
  | 12 => ⟨1763641, 879674, 883967, 879674, 25678814, 51482970, false⟩
  | 13 => ⟨1763691, 875926, 887765, 875926, 25568666, 51482970, false⟩
  | 14 => ⟨1763664, 877536, 886128, 877536, 25616062, 51482970, false⟩
  | 15 => ⟨1763686, 876154, 887532, 876154, 25575404, 51482970, true⟩
  | 16 => ⟨1766402, 842043, 924359, 842043, 24541890, 51482970, false⟩
  | 17 => ⟨1763715, 874796, 888919, 874796, 25535352, 51482970, false⟩
  | 18 => ⟨1763730, 874204, 889526, 874204, 25517848, 51482970, true⟩
  | 19 => ⟨1763652, 878499, 885153, 878499, 25644364, 51482970, true⟩
  | 20 => ⟨1763687, 876131, 887556, 876131, 25574726, 51482970, true⟩
  | 21 => ⟨1764803, 855658, 909145, 855658, 24961304, 51482970, true⟩
  | 22 => ⟨1763714, 874850, 888864, 874850, 25536922, 51482970, false⟩
  | 23 => ⟨1763873, 869831, 894042, 869831, 25388142, 51482970, true⟩
  | 24 => ⟨26452746366, 1, 1849304285183, 1, 0, 51482970, false⟩
  | 27 => ⟨1763636, 880628, 883008, 880628, 25706740, 51482970, true⟩
  | 31 => ⟨6814685, 297484, 6517201, 297484, 2752912, 63063000, false⟩
  | 32 => ⟨2468223, 484596, 1983627, 484596, 12381408, 63063000, false⟩
  | 33 => ⟨1891763, 658335, 1233428, 658335, 21945952, 63063000, false⟩
  | 34 => ⟨1773726, 808148, 965578, 808148, 28732844, 63063000, false⟩
  | 36 => ⟨1763655, 878194, 885461, 878194, 31401568, 63063000, true⟩
  | 37 => ⟨1763882, 869614, 894268, 869614, 31090772, 63063000, false⟩
  | 38 => ⟨1763679, 876583, 887096, 876583, 31343532, 63063000, false⟩
  | 39 => ⟨1763637, 880344, 883293, 880344, 31478740, 63063000, true⟩
  | 41 => ⟨1763700, 875475, 888225, 875475, 31303544, 63063000, true⟩
  | 42 => ⟨1763736, 873955, 889781, 873955, 31248548, 63063000, false⟩
  | 44 => ⟨1763635, 880945, 882690, 880945, 31500300, 63063000, false⟩
  | 47 => ⟨200191572, 149035, 200042537, 149035, 46948, 63063000, true⟩
  | 48 => ⟨1763643, 879406, 884237, 879406, 31445092, 63063000, true⟩
  | 49 => ⟨1763638, 880144, 883494, 880144, 31471596, 63063000, false⟩
  | 51 => ⟨1763637, 880456, 883181, 880456, 31482760, 63063000, false⟩
  | 54 => ⟨195676693, 149509, 195527184, 149509, 48184, 63063000, true⟩
  | 57 => ⟨1763636, 880501, 883135, 880501, 31484372, 63063000, false⟩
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
noncomputable def moveCoefficient : ℝ := 1349098 / 100000

theorem stage_width_coefficient :
    (widthScore : ℝ) / 4 < moveCoefficient := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : widthScore / 4 < 1349098 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
