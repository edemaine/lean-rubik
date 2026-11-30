module

public import Rubik.Slotnet61RareRates
public import Rubik.SparseRowPatterns
import Mathlib.Tactic

/-! Widths and weight limits for the 58 dense stages and three sparse ones.
The widths are multiples of a common unit so the binomial estimates
require no rounding. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def substripWidth (stage : Fin 61) (unit : ℕ) : ℕ :=
  if stage = 0 then 1408 * unit else
  if stage = 1 then 11264 * unit else
  if stage = 31 then 512 * unit else
  176 * unit

def substripLimit (stage : Fin 61) (unit : ℕ) : ℕ :=
  if stage = 0 then 22 * unit else
  if stage = 1 then 11 * unit else
  if stage = 31 then 32 * unit else
  176 * unit

private theorem patterns_mono_width (small large limit : ℕ) (h : small ≤ large) :
    (SparseRowPatterns.patterns small limit).card ≤ (SparseRowPatterns.patterns large limit).card := by
  simp only [SparseRowPatterns.patterns_card]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.choose_le_choose i h

theorem block_patterns_le (stage : Fin 61) (unit rows : ℕ)
    (h : rows ≤ substripWidth stage unit) :
    (SparseRowPatterns.patterns rows (substripLimit stage unit)).card ≤ 2 ^ (176 * unit) := by
  have hfull : (SparseRowPatterns.patterns (substripWidth stage unit)
      (substripLimit stage unit)).card ≤ 2 ^ (176 * unit) := by
    unfold substripWidth substripLimit
    by_cases hfirst : stage = 0
    · rw [ite_eq_left hfirst, ite_eq_left hfirst]
      simpa only [SparseRowPatterns.patterns_card, ← Nat.mul_assoc, Nat.reduceMul] using
        SparseRowPatterns.sparse64 (22 * unit)
    rw [ite_eq_right hfirst, ite_eq_right hfirst]
    by_cases hsecond : stage = 1
    · rw [ite_eq_left hsecond, ite_eq_left hsecond]
      simpa only [SparseRowPatterns.patterns_card, ← Nat.mul_assoc, Nat.reduceMul] using
        SparseRowPatterns.sparse1024 (11 * unit)
    rw [ite_eq_right hsecond, ite_eq_right hsecond]
    by_cases hthird : stage = 31
    · rw [ite_eq_left hthird, ite_eq_left hthird]
      simpa only [SparseRowPatterns.patterns_card, ← Nat.mul_assoc, Nat.reduceMul] using
        SparseRowPatterns.sparse16 (16 * unit)
    rw [ite_eq_right hthird, ite_eq_right hthird]
    unfold SparseRowPatterns.patterns SparseRowPatterns.patternsOn
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  exact (patterns_mono_width rows _ _ h).trans hfull

/-- The sum of the dense width divided by each stage's width. -/
theorem stage_width_cost :
    (∑ i : Fin 61, 176 / (substripWidth i 1 : ℚ)) = 3743 / 64 := by
  decide +kernel

end Rubik.Cube.Slotnet61
