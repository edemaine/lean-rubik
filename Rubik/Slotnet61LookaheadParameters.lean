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
abbrev defaultBits : ℕ := 1179648

/-- At most this many rows per encoding bit, including the rare-branch allowance. -/
abbrev rowsPerBit : ℕ := 15000

def defaultParameters (stage : Fin 61) : BlockParameters :=
  match stage.val with
  | 0 => ⟨9289538, 162284, 9127254, 162284, 899384, 51482970, false⟩
  | 1 => ⟨1443092, 366441, 1076651, 366441, 13072948, 51482970, true⟩
  | 2 => ⟨2424864, 256050, 2168814, 256050, 5436260, 51482970, false⟩
  | 3 => ⟨1215216, 485631, 729585, 485631, 20573874, 51482970, false⟩
  | 4 => ⟨1202814, 503355, 699459, 503355, 21544620, 51482970, false⟩
  | 5 => ⟨1224878, 474467, 750411, 474467, 19942362, 51482970, true⟩
  | 6 => ⟨1186240, 541092, 645148, 541092, 23483424, 51482970, false⟩
  | 7 => ⟨1186677, 539607, 647070, 539607, 23410388, 51482970, true⟩
  | 8 => ⟨1188633, 533529, 655104, 533529, 23108588, 51482970, false⟩
  | 9 => ⟨1180824, 568470, 612354, 568470, 24784796, 51482970, true⟩
  | 10 => ⟨1194390, 519187, 675203, 519187, 22378996, 51482970, true⟩
  | 11 => ⟨1188572, 533708, 654864, 533708, 23117526, 51482970, true⟩
  | 12 => ⟨1184709, 546791, 637918, 546791, 23761452, 51482970, false⟩
  | 13 => ⟨1188600, 533625, 654975, 533625, 23113370, 51482970, true⟩
  | 15 => ⟨1182542, 556838, 625704, 556838, 24242382, 51482970, false⟩
  | 16 => ⟨1184775, 546526, 638249, 546526, 23748620, 51482970, false⟩
  | 17 => ⟨1179901, 579774, 600127, 579774, 25297440, 51482970, false⟩
  | 18 => ⟨1189788, 530293, 659495, 530293, 22946140, 51482970, true⟩
  | 19 => ⟨1184898, 546040, 638858, 546040, 23725040, 51482970, false⟩
  | 20 => ⟨1182164, 558982, 623182, 558982, 24343532, 51482970, false⟩
  | 21 => ⟨1179966, 578566, 601400, 578566, 25243330, 51482970, false⟩
  | 22 => ⟨1185199, 544873, 640326, 544873, 23668314, 51482970, true⟩
  | 24 => ⟨17421200222, 60233, 17421139989, 60233, 178, 51482970, false⟩
  | 25 => ⟨129002234, 100204, 128902030, 100204, 39990, 51482970, false⟩
  | 27 => ⟨1179852, 580771, 599081, 580771, 25342002, 51482970, true⟩
  | 28 => ⟨1179699, 585273, 594426, 585273, 25541736, 51482970, false⟩
  | 31 => ⟨3095786, 229405, 2866381, 229405, 4673100, 63063000, false⟩
  | 32 => ⟨1494303, 353631, 1140672, 353631, 14924028, 63063000, false⟩
  | 33 => ⟨1246344, 454496, 791848, 454496, 22996716, 63063000, false⟩
  | 34 => ⟨1192661, 523081, 669580, 523081, 27658340, 63063000, true⟩
  | 35 => ⟨1183123, 553824, 629299, 553824, 29519984, 63063000, true⟩
  | 36 => ⟨1181090, 566247, 614843, 566247, 30234116, 63063000, true⟩
  | 37 => ⟨1179995, 578076, 601919, 578076, 30894328, 63063000, true⟩
  | 38 => ⟨1181164, 565672, 615492, 565672, 30201508, 63063000, false⟩
  | 39 => ⟨1179666, 587111, 592555, 587111, 31385968, 63063000, false⟩
  | 41 => ⟨1180320, 573570, 606750, 573570, 30645072, 63063000, true⟩
  | 42 => ⟨1179706, 584949, 594757, 584949, 31269336, 63063000, true⟩
  | 44 => ⟨1179649, 589153, 590496, 589153, 31495592, 63063000, true⟩
  | 45 => ⟨1179872, 580361, 599511, 580361, 31019692, 63063000, true⟩
  | 46 => ⟨1181208, 565336, 615872, 565336, 30182432, 63063000, false⟩
  | 47 => ⟨51256035, 115219, 51140816, 115219, 141760, 63063000, true⟩
  | 48 => ⟨1179649, 589174, 590475, 589174, 31496700, 63063000, false⟩
  | 49 => ⟨1179652, 588436, 591216, 588436, 31457144, 63063000, true⟩
  | 50 => ⟨1179649, 589074, 590575, 589074, 31491340, 63063000, true⟩
  | 51 => ⟨1179658, 587781, 591877, 587781, 31421972, 63063000, true⟩
  | 54 => ⟨52545324, 114751, 52430573, 114751, 137720, 63063000, true⟩
  | 55 => ⟨1179653, 588290, 591363, 588290, 31449324, 63063000, false⟩
  | 56 => ⟨1179664, 587206, 592458, 587206, 31391076, 63063000, false⟩
  | 57 => ⟨1179649, 589180, 590469, 589180, 31497032, 63063000, true⟩
  | 58 => ⟨1179684, 585982, 593702, 585982, 31325136, 63063000, false⟩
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
noncomputable def moveCoefficient : ℝ := 1360483 / 100000

theorem stage_width_coefficient :
    (widthScore : ℝ) / 4 < moveCoefficient := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : widthScore / 4 < 1360483 / 100000)
  push_cast at h
  exact h

end Rubik.Cube.Slotnet61.Lookahead
