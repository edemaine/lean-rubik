module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card


/-! The strip decomposition of a Boolean grid by equal column patterns (§3.3 and §4.5). -/

@[expose] public section

namespace Rubik

open Finset
open scoped BigOperators

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The active rows of a column, restricted to one strip. -/
def pattern (hit : I → J → Bool) (strip : Finset I) (j : J) : Finset I :=
  strip.filter (fun i => hit i j = true)

/-- Group all columns in the strip with the same active row set. -/
def columns (hit : I → J → Bool) (strip : Finset I) (allColumns : Finset J)
    (rows : Finset I) : Finset J :=
  allColumns.filter (fun j => pattern hit strip j = rows)

omit [DecidableEq I] [DecidableEq J] in
theorem pattern_mem_powerset (hit : I → J → Bool) (strip : Finset I) (j : J) :
    pattern hit strip j ∈ strip.powerset :=
  mem_powerset.mpr (filter_subset _ _)

omit [DecidableEq J] in
theorem rectangle_cover (hit : I → J → Bool) (strip : Finset I) (allColumns : Finset J)
    (i : I) (j : J) :
    (∃! rows : Finset I, rows ∈ strip.powerset ∧
      i ∈ rows ∧ j ∈ columns hit strip allColumns rows) ↔
      i ∈ strip ∧ j ∈ allColumns ∧ hit i j = true := by
  constructor
  · rintro ⟨rows, ⟨_, hi, hj⟩, _⟩
    obtain ⟨hcol, heq⟩ := mem_filter.mp hj
    subst rows
    obtain ⟨hi, hh⟩ := mem_filter.mp hi
    exact ⟨hi, hcol, hh⟩
  · rintro ⟨hi, hj, hh⟩
    exact ⟨pattern hit strip j,
      ⟨pattern_mem_powerset _ _ _, mem_filter.mpr ⟨hi, hh⟩, mem_filter.mpr ⟨hj, rfl⟩⟩,
      fun _ h => (mem_filter.mp h.2.2).2.symm⟩

omit [DecidableEq J] in
theorem sum_column_cards (hit : I → J → Bool) (strip : Finset I) (allColumns : Finset J) :
    (∑ rows ∈ strip.powerset, (columns hit strip allColumns rows).card) = allColumns.card :=
  (card_eq_sum_card_fiberwise (fun j _ => pattern_mem_powerset hit strip j)).symm

omit [DecidableEq I] in
theorem sum_row_cards_le (strip : Finset I) :
    (∑ rows ∈ strip.powerset, rows.card) ≤ strip.card * 2 ^ strip.card := by
  calc
    _ ≤ ∑ _rows ∈ strip.powerset, strip.card :=
      sum_le_sum (fun _rows hr => card_le_card (mem_powerset.mp hr))
    _ = _ := by simp [card_powerset, Nat.mul_comm]

omit [DecidableEq J] in
/-- Cost of one strip when a rectangle costs a fixed overhead plus a charge per row
and per column. Empty rectangles can be omitted. -/
theorem strip_cost_le (hit : I → J → Bool) (strip : Finset I) (allColumns : Finset J)
    (fixed rowCost columnCost : ℕ) :
    (∑ rows ∈ strip.powerset,
      (fixed + rowCost * rows.card + columnCost * (columns hit strip allColumns rows).card))
      ≤ columnCost * allColumns.card + (fixed + rowCost * strip.card) * 2 ^ strip.card := by
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    sum_column_cards, card_powerset]
  calc
    _ ≤ 2 ^ strip.card * fixed + rowCost * (strip.card * 2 ^ strip.card) +
          columnCost * allColumns.card := by
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (sum_row_cards_le _)) _) _
    _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]; ac_rfl

end Rubik
