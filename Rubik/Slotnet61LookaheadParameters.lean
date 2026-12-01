module

public import Rubik.SparseRowPatterns
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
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
  | 0 => ⟨11264, 13, 11251, 13, 58627, 51482970, false⟩
  | 1 => ⟨339, 39, 300, 39, 5902423, 51482970, true⟩
  | 2 => ⟨1222, 25, 1197, 25, 1045044, 51482970, false⟩
  | 3 => ⟨182, 70, 112, 70, 19692640, 51482970, false⟩
  | 4 => ⟨178, 76, 102, 76, 21742683, 51482970, false⟩
  | 5 => ⟨210, 56, 154, 56, 13480574, 51482970, true⟩
  | 6 => ⟨177, 80, 97, 80, 23099710, 51482970, false⟩
  | 7 => ⟨177, 80, 97, 80, 23014959, 51482970, true⟩
  | 10 => ⟨179, 75, 104, 75, 21245090, 51482970, true⟩
  | 11 => ⟨177, 80, 97, 80, 23172465, 51482970, true⟩
  | 13 => ⟨177, 78, 99, 78, 22507953, 51482970, true⟩
  | 18 => ⟨178, 75, 103, 75, 21595495, 51482970, true⟩
  | 24 => ⟨11264, 1, 11263, 1, 574, 51482970, true⟩
  | 26 => ⟨177, 80, 97, 80, 23183142, 51482970, false⟩
  | 28 => ⟨178, 76, 102, 76, 21873829, 51482970, true⟩
  | 31 => ⟨383, 37, 346, 37, 6062392, 63063000, false⟩
  | 32 => ⟨221, 53, 168, 53, 14823472, 63063000, false⟩
  | 33 => ⟨177, 79, 98, 79, 27834840, 63063000, false⟩
  | 34 => ⟨183, 69, 114, 69, 23655196, 63063000, true⟩
  | 36 => ⟨177, 80, 97, 80, 28337264, 63063000, true⟩
  | 47 => ⟨3884, 19, 3865, 19, 306852, 63063000, false⟩
  | 54 => ⟨4304, 19, 4285, 19, 276628, 63063000, false⟩
  | _ => ⟨176, 176, 1, 1, 0, 1, false⟩

def blockWidth (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).width * unit

def blockLimit (stage : Fin 61) (unit : ℕ) : ℕ := (parameters stage).limit * unit

noncomputable def rate (stage : Fin 61) : ℝ :=
  ((parameters stage).numerator : ℝ) / (parameters stage).denominator

private def EncodingCheck (p : BlockParameters) : Prop :=
  p.limit ≤ p.width ∧ p.onWeight ≤ p.offWeight ∧ 0 < p.onWeight ∧
    (p.offWeight + p.onWeight) ^ p.width ≤
      2 ^ 176 * (p.offWeight ^ (p.width - p.limit) * p.onWeight ^ p.limit)

private instance (p : BlockParameters) : Decidable (EncodingCheck p) := by
  unfold EncodingCheck
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem encodingChecked : ∀ i : Fin 61, EncodingCheck (parameters i) := by
  decide +kernel

theorem pattern_count_le (stage : Fin 61) (unit rows : ℕ)
    (hrows : rows ≤ blockWidth stage unit) :
    (SparseRowPatterns.patterns rows (blockLimit stage unit)).card ≤ 2 ^ (176 * unit) := by
  let p := parameters stage
  obtain ⟨hlimit, hweights, hon, hblock⟩ := encodingChecked stage
  have hfull := SparseRowPatterns.card_le_of_ratio_block_bound p.width p.limit
    176 p.offWeight p.onWeight unit hlimit hweights hon hblock
  apply le_trans _ hfull
  simp only [SparseRowPatterns.patterns_card]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.choose_le_choose i hrows

theorem width_positive (i : Fin 61) {u : ℕ} (hu : 0 < u) : 0 < blockWidth i u :=
  Nat.mul_pos ((by decide : ∀ i : Fin 61, 0 < (parameters i).width) i) hu

theorem denominator_positive (i : Fin 61) : 0 < (parameters i).denominator :=
  (by decide : ∀ i : Fin 61, 0 < (parameters i).denominator) i

theorem stage_width_cost :
    (∑ i : Fin 61, 176 / (blockWidth i 1 : ℚ)) =
      58935591997202100105310603 / 1077168701425558178634080 := by
  decide +kernel

theorem stage_width_cost_real :
    (∑ i : Fin 61, 176 / (blockWidth i 1 : ℝ)) =
      58935591997202100105310603 / 1077168701425558178634080 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) stage_width_cost
  push_cast at h
  exact h

theorem stage_width_coefficient :
    (∑ i : Fin 61, 176 / (blockWidth i 1 : ℝ)) / 4 < 136784 / 10000 := by
  rw [stage_width_cost_real]
  norm_num

private def TailCheck (p : BlockParameters) : Prop :=
  4096 * ((256 * p.denominator + p.numerator) ^ p.width * 256 ^ p.limit) ≤
    4095 * ((256 * p.denominator) ^ p.width * 257 ^ p.limit)

private instance (p : BlockParameters) : Decidable (TailCheck p) := by
  unfold TailCheck
  infer_instance

-- The two widest blocks use a geometric bound so the kernel does not
-- have to normalize hundred-thousand-digit integers for their tail checks.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem tailChecked : ∀ i : Fin 61, i ≠ 0 → i ≠ 24 → TailCheck (parameters i) := by
  decide +kernel

private theorem one_block_decay_of_counts (a b w k : ℕ) (hb : 0 < b)
    (h : 4096 * ((256 * b + a) ^ w * 256 ^ k) ≤ 4095 * ((256 * b) ^ w * 257 ^ k)) :
    (1 + ((a : ℝ) / b) / 256) ^ w / (257 / 256 : ℝ) ^ k ≤ 4095 / 4096 := by
  have hB : 0 < (b : ℝ) := by exact_mod_cast hb
  have he : (1 : ℝ) + ((a : ℝ) / b) / 256 = (256 * (b : ℝ) + a) / (256 * b) := by
    field_simp
  rw [he, div_pow, div_pow, div_div_div_eq]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  have h' : (4096 : ℝ) * ((256 * (b : ℝ) + a) ^ w * 256 ^ k) ≤
      4095 * ((256 * (b : ℝ)) ^ w * 257 ^ k) := by exact_mod_cast h
  simpa only [mul_comm (4095 : ℝ), mul_comm (4096 : ℝ)] using h'

private theorem pow_geometric (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) (sq_nonneg x)]

private theorem grouped_decay (x : ℝ) (n g k : ℕ) (hx : 0 ≤ x)
    (hpos : 0 < 1 - n * x)
    (hgroup : (1 / (1 - n * x)) ^ g / (257 / 256 : ℝ) ^ k ≤ 4095 / 4096) :
    (1 + x) ^ (n * g) / (257 / 256 : ℝ) ^ k ≤ 4095 / 4096 := by
  have hn := (le_div_iff₀ hpos).mpr (pow_geometric x hx n)
  rw [pow_mul]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn g) (by positivity)).trans hgroup

private theorem one_block_decay (stage : Fin 61) :
    (1 + rate stage / 256) ^ blockWidth stage 1 /
      (257 / 256 : ℝ) ^ blockLimit stage 1 ≤ 4095 / 4096 := by
  by_cases h0 : stage = 0
  · subst stage
    change (1 + ((58627 : ℝ) / 51482970) / 256) ^ (2816 * 4) /
      (257 / 256 : ℝ) ^ 13 ≤ 4095 / 4096
    exact grouped_decay _ 2816 4 13 (by norm_num) (by norm_num) (by norm_num)
  by_cases h24 : stage = 24
  · subst stage
    change (1 + ((574 : ℝ) / 51482970) / 256) ^ (11264 * 1) /
      (257 / 256 : ℝ) ^ 1 ≤ 4095 / 4096
    exact grouped_decay _ 11264 1 1 (by norm_num) (by norm_num) (by norm_num)
  simpa only [blockWidth, blockLimit, Nat.mul_one, rate] using
    one_block_decay_of_counts _ _ _ _ (denominator_positive stage) (tailChecked stage h0 h24)

theorem rarity_decay (stage : Fin 61) (u rows : ℕ) (h : rows ≤ blockWidth stage u) :
    (1 + ((257 / 256 : ℝ) - 1) * rate stage) ^ rows /
      (257 / 256 : ℝ) ^ blockLimit stage u ≤ (4095 / 4096 : ℝ) ^ u := by
  have hp : 0 ≤ rate stage := by unfold rate; positivity
  have hbase : (1 : ℝ) + (257 / 256 - 1) * rate stage = 1 + rate stage / 256 := by ring
  rw [hbase]
  calc
    _ ≤ (1 + rate stage / 256) ^ blockWidth stage u /
        (257 / 256 : ℝ) ^ blockLimit stage u :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) (by positivity)
    _ = ((1 + rate stage / 256) ^ blockWidth stage 1 /
        (257 / 256 : ℝ) ^ blockLimit stage 1) ^ u := by
      simp only [blockWidth, blockLimit, Nat.mul_one, pow_mul, div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (one_block_decay stage) _

end Rubik.Cube.Slotnet61.Lookahead
