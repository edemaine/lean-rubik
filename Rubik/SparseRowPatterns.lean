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

theorem weighted_card_le (w k h : ℕ) (hk : k ≤ w) (hh : 1 ≤ h) :
    (patterns w k).card * h ^ (w - k) ≤ (h + 1) ^ w := by
  rw [patterns_card, sum_mul]
  calc
    _ ≤ ∑ i ∈ range (k + 1), w.choose i * h ^ (w - i) := by
      apply sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh
        (Nat.sub_le_sub_left (Nat.le_of_lt_succ (mem_range.mp hi)) w))
    _ ≤ ∑ i ∈ range (w + 1), w.choose i * h ^ (w - i) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
      intro i _ _
      exact Nat.zero_le _
    _ = (h + 1) ^ w := by
      rw [add_comm h 1, add_pow 1 h]
      simp only [one_pow, mul_one, Nat.cast_id, mul_comm]

/-- A finite inequality for one block gives a bound for any number of blocks. -/
theorem card_le_of_block_bound (block limit rate h t : ℕ)
    (hl : limit ≤ block) (hh : 1 ≤ h) (hblock : (h + 1) ^ block ≤ 2 ^ rate * h ^ (block - limit)) :
    (patterns (block * t) (limit * t)).card ≤ 2 ^ (rate * t) := by
  have ha := weighted_card_le (block * t) (limit * t) h (Nat.mul_le_mul_right t hl) hh
  rw [← Nat.mul_sub_right_distrib, pow_mul h, pow_mul (h + 1)] at ha
  have hb : ((h + 1) ^ block) ^ t ≤ (2 ^ rate) ^ t * (h ^ (block - limit)) ^ t := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hblock t
  rw [← pow_mul 2 rate t] at hb
  have hc := ha.trans hb
  have hpos : 0 < (h ^ (block - limit)) ^ t := pow_pos (pow_pos (by omega : 0 < h) _) _
  exact Nat.le_of_mul_le_mul_right hc hpos

theorem sparse64 (t : ℕ) : (patterns (64 * t) t).card ≤ 2 ^ (8 * t) := by
  simpa only [Nat.one_mul] using card_le_of_block_bound 64 1 8 63 t
    (by decide) (by decide) (by decide +kernel)

theorem sparse1024 (t : ℕ) : (patterns (1024 * t) t).card ≤ 2 ^ (16 * t) := by
  simpa only [Nat.one_mul] using card_le_of_block_bound 1024 1 16 1023 t
    (by decide) (by decide) (by decide +kernel)

theorem sparse16 (t : ℕ) : (patterns (32 * t) (2 * t)).card ≤ 2 ^ (11 * t) :=
  card_le_of_block_bound 32 2 11 15 t (by decide) (by decide) (by decide +kernel)

end Rubik.SparseRowPatterns
