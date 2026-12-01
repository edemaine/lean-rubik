module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! A row walk can visit only settings below a prescribed weight.
A weighted binomial sum bounds how many such settings it visits. -/

@[expose] public section

namespace Rubik.SparseRowPatterns

open Finset

def patternsOn {R : Type*} (rows : Finset R) (k : ℕ) : Finset (Finset R) :=
  rows.powerset.filter fun s => s.card ≤ k

/-- Row settings of weight at most `k`. -/
def patterns (w k : ℕ) : Finset (Finset (Fin w)) :=
  patternsOn univ k

theorem patternsOn_card {R : Type*} (rows : Finset R) (k : ℕ) :
    (patternsOn rows k).card = ∑ i ∈ range (k + 1), rows.card.choose i := by
  let indexed := (range (k + 1)).disjiUnion (fun i => rows.powersetCard i)
    (rows.pairwise_disjoint_powersetCard.set_pairwise _)
  have heq : patternsOn rows k = indexed := by
    ext s
    constructor
    · intro hs
      have h := mem_filter.mp hs
      exact mem_disjiUnion.mpr ⟨s.card, mem_range.mpr (Nat.lt_succ_of_le h.2),
        mem_powersetCard.mpr ⟨mem_powerset.mp h.1, rfl⟩⟩
    · intro hs
      obtain ⟨i, hi, hs⟩ := mem_disjiUnion.mp hs
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hcard ▸ Nat.le_of_lt_succ (mem_range.mp hi)⟩
  rw [heq]
  calc
    indexed.card = ∑ i ∈ range (k + 1), (rows.powersetCard i).card :=
      card_disjiUnion _ _ _
    _ = _ := by simp [card_powersetCard]

theorem patterns_card (w k : ℕ) :
    (patterns w k).card = ∑ i ∈ range (k + 1), w.choose i := by
  simp [patterns, patternsOn_card]

theorem weighted_card_le_ratio (w k a b : ℕ) (hk : k ≤ w) (hba : b ≤ a) :
    (patterns w k).card * (a ^ (w - k) * b ^ k) ≤ (a + b) ^ w := by
  rw [patterns_card, sum_mul]
  calc
    _ ≤ ∑ i ∈ range (k + 1), w.choose i * (a ^ (w - i) * b ^ i) := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      calc
        a ^ (w - k) * b ^ k =
            (a ^ (w - k) * b ^ i) * b ^ (k - i) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hik]
        _ ≤ (a ^ (w - k) * b ^ i) * a ^ (k - i) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)
        _ = a ^ (w - i) * b ^ i := by
          rw [mul_right_comm, ← pow_add, show w - k + (k - i) = w - i by omega]
    _ ≤ ∑ i ∈ range (w + 1), w.choose i * (a ^ (w - i) * b ^ i) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
      intro i _ _
      exact Nat.zero_le _
    _ = (a + b) ^ w := by
      rw [add_comm a b, add_pow b a]
      simp only [Nat.cast_id, mul_assoc, mul_comm]

theorem weighted_card_le (w k h : ℕ) (hk : k ≤ w) (hh : 1 ≤ h) :
    (patterns w k).card * h ^ (w - k) ≤ (h + 1) ^ w := by
  simpa using weighted_card_le_ratio w k h 1 hk hh

/-- Test one block with a positive rational weight ratio `a / b`. -/
theorem card_le_of_ratio_block_bound (block limit rate a b t : ℕ)
    (hl : limit ≤ block) (hba : b ≤ a) (hb : 0 < b)
    (hblock : (a + b) ^ block ≤ 2 ^ rate * (a ^ (block - limit) * b ^ limit)) :
    (patterns (block * t) (limit * t)).card ≤ 2 ^ (rate * t) := by
  have h := weighted_card_le_ratio (block * t) (limit * t) a b (Nat.mul_le_mul_right t hl) hba
  rw [← Nat.mul_sub_right_distrib, pow_mul a, pow_mul b, pow_mul (a + b), ← mul_pow] at h
  have hscaled := Nat.pow_le_pow_left hblock t
  rw [mul_pow, ← pow_mul 2 rate t] at hscaled
  have ha : 0 < a := hb.trans_le hba
  exact Nat.le_of_mul_le_mul_right (h.trans hscaled) (by positivity)

/-- A finite inequality for one block gives a bound for any number of blocks. -/
theorem card_le_of_block_bound (block limit rate h t : ℕ)
    (hl : limit ≤ block) (hh : 1 ≤ h) (hblock : (h + 1) ^ block ≤ 2 ^ rate * h ^ (block - limit)) :
    (patterns (block * t) (limit * t)).card ≤ 2 ^ (rate * t) := by
  exact card_le_of_ratio_block_bound block limit rate h 1 t hl hh (by decide) (by simpa using hblock)

theorem sparse64 (t : ℕ) : (patterns (64 * t) t).card ≤ 2 ^ (8 * t) := by
  simpa only [Nat.one_mul] using card_le_of_block_bound 64 1 8 63 t
    (by decide) (by decide) (by decide +kernel)

theorem sparse1024 (t : ℕ) : (patterns (1024 * t) t).card ≤ 2 ^ (16 * t) := by
  simpa only [Nat.one_mul] using card_le_of_block_bound 1024 1 16 1023 t
    (by decide) (by decide) (by decide +kernel)

theorem sparse16 (t : ℕ) : (patterns (32 * t) (2 * t)).card ≤ 2 ^ (11 * t) :=
  card_le_of_block_bound 32 2 11 15 t (by decide) (by decide) (by decide +kernel)

end Rubik.SparseRowPatterns
