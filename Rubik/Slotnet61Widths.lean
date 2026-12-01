module

public import Rubik.Slotnet61RareRates
public import Rubik.SparseRowPatterns
import Mathlib.Tactic

/-! Widths and weight limits for the 53 dense stages and eight sparse ones.
The widths are multiples of a common unit so the binomial estimates
require no rounding. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

def sparseStageList : List (Fin 61) := [0, 1, 2, 3, 4, 31, 32, 33]

theorem mem_sparseStageList (i : Fin 61) : i ∈ sparseStageList ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 31 ∨ i = 32 ∨ i = 33 := by
  simp [sparseStageList]

def substripWidth (stage : Fin 61) (unit : ℕ) : ℕ :=
  if stage = 0 then 1489 * unit else
  if stage = 1 then 11264 * unit else
  if stage = 2 then 380 * unit else
  if stage = 3 then 223 * unit else
  if stage = 4 then 188 * unit else
  if stage = 31 then 535 * unit else
  if stage = 32 then 245 * unit else
  if stage = 33 then 183 * unit else
  176 * unit

def substripLimit (stage : Fin 61) (unit : ℕ) : ℕ :=
  if stage = 0 then 23 * unit else
  if stage = 1 then 11 * unit else
  if stage = 2 then 37 * unit else
  if stage = 3 then 52 * unit else
  if stage = 4 then 66 * unit else
  if stage = 31 then 32 * unit else
  if stage = 32 then 48 * unit else
  if stage = 33 then 68 * unit else
  176 * unit

theorem dense_width_eq_limit (i : Fin 61) (u : ℕ) (hi : i ∉ sparseStageList) :
    substripWidth i u = substripLimit i u := by
  unfold substripWidth substripLimit
  split_ifs
  all_goals first | rfl | exact False.elim (hi (by simp_all [sparseStageList]))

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
    by_cases h0 : stage = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      exact SparseRowPatterns.card_le_of_block_bound 1489 23 176 64 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : stage = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      simpa only [SparseRowPatterns.patterns_card, ← Nat.mul_assoc, Nat.reduceMul] using
        SparseRowPatterns.sparse1024 (11 * unit)
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : stage = 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      exact SparseRowPatterns.card_le_of_block_bound 380 37 176 9 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : stage = 3
    · rw [ite_eq_left h3, ite_eq_left h3]
      exact SparseRowPatterns.card_le_of_block_bound 223 52 176 3 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h4 : stage = 4
    · rw [ite_eq_left h4, ite_eq_left h4]
      exact SparseRowPatterns.card_le_of_block_bound 188 66 176 2 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h4, ite_eq_right h4]
    by_cases h31 : stage = 31
    · rw [ite_eq_left h31, ite_eq_left h31]
      exact SparseRowPatterns.card_le_of_block_bound 535 32 176 16 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h31, ite_eq_right h31]
    by_cases h32 : stage = 32
    · rw [ite_eq_left h32, ite_eq_left h32]
      exact SparseRowPatterns.card_le_of_block_bound 245 48 176 4 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h32, ite_eq_right h32]
    by_cases h33 : stage = 33
    · rw [ite_eq_left h33, ite_eq_left h33]
      exact SparseRowPatterns.card_le_of_block_bound 183 68 176 2 unit
        (by decide) (by decide) (by decide +kernel)
    rw [ite_eq_right h33, ite_eq_right h33]
    unfold SparseRowPatterns.patterns SparseRowPatterns.patternsOn
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  exact (patterns_mono_width rows _ _ h).trans hfull

/-- The sum of the dense width divided by each stage's width. -/
theorem stage_width_cost :
    (∑ i : Fin 61, 176 / (substripWidth i 1 : ℚ)) = 5219454186100407283 / 91039936357567680 := by
  decide +kernel

end Rubik.Cube.Slotnet61
