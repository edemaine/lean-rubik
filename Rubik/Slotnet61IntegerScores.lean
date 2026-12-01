module

public import Rubik.Slotnet61RowSelection
import Mathlib.Tactic

/-! Exact integer scores for the conditional-expectation selector. The common
denominator depends on the maximum block width, so comparisons never require
adding rational numbers with unrelated denominators. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Finset ColumnConditionalExpectation

def den : ℕ := 16 * 17 * 735471 * 12870

def off : ℕ := den

def on : ℕ := 17 * (den / 16)

def inverse : ℕ := 16 * (den / 17)

def unset (stage : Fin 61) : ℕ :=
  den + (den / (16 * rareDenominator stage)) * rareNumerator stage

theorem den_pos : 0 < den := by decide

theorem unset_pos (stage : Fin 61) : 0 < unset stage :=
  den_pos.trans_le (Nat.le_add_right ..)

theorem unset_le (stage : Fin 61) : unset stage ≤ 2 * den := by
  unfold unset rareDenominator rareNumerator
  split_ifs <;> norm_num [den] <;> omega

theorem unset_cast (stage : Fin 61) :
    (unset stage : ℚ) = den * (1 + rareRateRat stage / 16) := by
  unfold unset rareRateRat rareDenominator
  split_ifs <;> push_cast <;> norm_num [den] <;> ring

private theorem on_cast : (on : ℚ) = den * (17 / 16) := by norm_num [on, den]

private theorem inverse_cast : (inverse : ℚ) = den / (17 / 16) := by norm_num [inverse, den]

variable {m : ℕ}

noncomputable def factor (stage : Fin 61) (scramble : List (Move m))
    (row column : Fin m) (c : EvenWires) (a : Option EvenWires) : ℕ :=
  a.elim (unset stage) fun a => if pairBit stage scramble row column c a then on else off

noncomputable def product (stage : Fin 61) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires) (c : EvenWires) : ℕ :=
  ∏ r ∈ rows, factor stage scramble r column c (p r)

theorem product_cast (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires) (c : EvenWires) :
    (product stage scramble rows column p c : ℚ) =
      (den : ℚ) ^ rows.card * (rowEvent stage u scramble rows column).product p c := by
  change (↑(∏ r ∈ rows, factor stage scramble r column c (p r)) : ℚ) =
    (den : ℚ) ^ rows.card *
      ∏ r ∈ rows, (rowEvent stage u scramble rows column).rowFactor p c r
  rw [Nat.cast_prod, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro r _
  cases h : p r with
  | none => simp [factor, Event.rowFactor, rowEvent, h, unset_cast]
  | some a =>
    simp only [factor, Event.rowFactor, rowEvent, h, Option.elim_some]
    split <;> simp [on_cast, off]

/-- Exact unsigned division removes the old factor before inserting the new one. -/
theorem product_replace (stage : Fin 61) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires)
    (c a : EvenWires) {j : Fin m} (hj : j ∈ rows) (hp : p j = none) :
    product stage scramble rows column (Function.update p j (some a)) c =
      product stage scramble rows column p c / unset stage *
        factor stage scramble j column c (some a) := by
  simp only [product]
  rw [← prod_erase_mul _ _ hj, ← prod_erase_mul _ _ hj]
  simp only [Function.update_self, hp, factor, Option.elim_none, Option.elim_some,
    Nat.mul_div_cancel _ (unset_pos stage)]
  congr 1
  apply prod_congr rfl
  intro r hr
  rw [Function.update_of_ne (mem_erase.mp hr).1]

def letters : ℕ := 310224200866619719680000

theorem letters_factorial : letters = Nat.factorial 24 / 2 := by
  norm_num [letters, Nat.factorial]

theorem letters_eq : letters = Fintype.card EvenWires := by
  simpa only [card_alternatingGroup, Fintype.card_fin] using letters_factorial

def denominator (budget : ℕ) : ℕ := letters * den ^ budget

def weight (budget width cutoff : ℕ) : ℕ :=
  width * inverse ^ cutoff * den ^ (budget - (width + cutoff))

def cachedScore (weight : ℕ) (p : Option EvenWires) (cache : EvenWires → ℕ) : ℕ :=
  weight * p.elim (∑ c, cache c) (fun c => letters * cache c)

noncomputable def score (budget : ℕ) (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires) : ℕ :=
  cachedScore (weight budget rows.card (substripLimit stage u))
    (p column) (product stage scramble rows column p)

/-- A row trial uses one division and multiplication per cached column letter. -/
theorem score_row_trial (budget : ℕ) (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (hc : column ∉ rows)
    (p : Fin m → Option EvenWires) (a : EvenWires) {j : Fin m} (hj : j ∈ rows)
    (hp : p j = none) :
    score budget stage u scramble rows column (Function.update p j (some a)) =
      cachedScore (weight budget rows.card (substripLimit stage u)) (p column)
        (fun c => product stage scramble rows column p c / unset stage *
          factor stage scramble j column c (some a)) := by
  have hne : column ≠ j := fun h => hc (h ▸ hj)
  unfold score
  rw [Function.update_of_ne hne]
  congr 1
  funext c
  exact product_replace stage scramble rows column p c a hj hp

/-- A column trial reads the cached product of the candidate and leaves it unchanged. -/
theorem score_column_trial (budget : ℕ) (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (hc : column ∉ rows)
    (p : Fin m → Option EvenWires) (a : EvenWires) :
    score budget stage u scramble rows column (Function.update p column (some a)) =
      weight budget rows.card (substripLimit stage u) *
        (letters * product stage scramble rows column p a) := by
  simp only [score, cachedScore, Function.update_self, Option.elim_some]
  congr 2
  apply prod_congr rfl
  intro r hr
  have hne : r ≠ column := fun h => hc (h ▸ hr)
  rw [Function.update_of_ne hne]

private theorem scale_product (b x y z t s d : ℚ) (h : x * y * z = d) :
    b * (x / t) * y * (z * s) = d * (b / t) * s := by
  rw [← h]
  ring

private theorem cast_weighted_sum {A : Type*} [Fintype A] [Nonempty A]
    (p : Option A) (cache : A → ℕ) (prod : A → ℚ) (a w : ℕ) (d b s : ℚ)
    (ha : a = Fintype.card A) (hw : (w : ℚ) * b = d * s)
    (hc : ∀ c, (cache c : ℚ) = b * prod c) :
    ((w * p.elim (∑ c, cache c) (fun c => a * cache c) : ℕ) : ℚ) =
      (a * d) * (s * p.elim (mean prod) prod) := by
  cases p with
  | none =>
    have hpos : (Fintype.card A : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := A)).ne'
    simp only [Option.elim_none, Nat.cast_mul, Nat.cast_sum, hc, ← mul_sum, mean, ha]
    rw [← mul_assoc, hw]
    field_simp
  | some c =>
    simp only [Option.elim_some, Nat.cast_mul, hc]
    rw [mul_left_comm (w : ℚ), ← mul_assoc (w : ℚ), hw]
    ring

/-- All events use the same multiplier, including events with an assigned column. -/
theorem score_cast (budget : ℕ) (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires)
    (hb : rows.card + substripLimit stage u ≤ budget) :
    (score budget stage u scramble rows column p : ℚ) =
      denominator budget * (rowEvent stage u scramble rows column).estimate p := by
  let e := rowEvent stage u scramble rows column
  have hpower : (den : ℚ) ^ substripLimit stage u *
      (den : ℚ) ^ (budget - (rows.card + substripLimit stage u)) *
      (den : ℚ) ^ rows.card = (den : ℚ) ^ budget := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hm : (weight budget rows.card (substripLimit stage u) : ℚ) *
      (den : ℚ) ^ rows.card = (den : ℚ) ^ budget * e.scale := by
    simp only [weight, Nat.cast_mul, Nat.cast_pow, inverse_cast]
    rw [div_pow]
    change _ = _ * ((rows.card : ℚ) / (17 / 16 : ℚ) ^ substripLimit stage u)
    simpa only [mul_one] using
      scale_product _ _ _ _ _ 1 _ hpower
  rw [denominator, Nat.cast_mul, Nat.cast_pow]
  exact cast_weighted_sum (p column) _ (e.product p) _ _ _ _ _ letters_eq hm
    (product_cast stage u scramble rows column p)

private theorem factor_le (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (b : EvenWires) (a : Option EvenWires) :
    factor stage scramble r c b a ≤ 2 * den := by
  cases a with
  | none => exact unset_le stage
  | some a => unfold factor; simp only [Option.elim_some]; split <;> norm_num [on, off, den]

theorem product_le (stage : Fin 61) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires) (c : EvenWires) :
    product stage scramble rows column p c ≤ (2 * den) ^ rows.card := by
  rw [product, ← prod_const]
  exact prod_le_prod fun r _ => factor_le stage scramble r column c (p r)

private theorem cache_sum_le {A : Type*} [Fintype A] (p : Option A) (cache : A → ℕ)
    (a b : ℕ) (ha : a = Fintype.card A) (hc : ∀ c, cache c ≤ b) :
    p.elim (∑ c, cache c) (fun c => a * cache c) ≤ a * b := by
  cases p with
  | none =>
    refine (sum_le_sum fun c _ => hc c).trans_eq ?_
    simp only [sum_const, nsmul_eq_mul, card_univ, ha, Nat.cast_id]
  | some c => exact Nat.mul_le_mul_left _ (hc c)

theorem weight_pow_le (budget width cutoff : ℕ) (hb : width + cutoff ≤ budget) :
    weight budget width cutoff * (letters * (2 * den) ^ width) ≤
      width * letters * (2 * den) ^ budget := by
  have hd : den ≤ 2 * den := by omega
  have hi : inverse ≤ 2 * den := by decide
  unfold weight
  calc
    _ ≤ width * (2 * den) ^ cutoff * (2 * den) ^ (budget - (width + cutoff)) *
        (letters * (2 * den) ^ width) :=
      Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
          (Nat.pow_le_pow_left hd _))
    _ = width * letters * (2 * den) ^ budget := by
      have h : (2 * den) ^ cutoff * (2 * den) ^ (budget - (width + cutoff)) *
          (2 * den) ^ width = (2 * den) ^ budget := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [← h]
      ac_rfl

theorem score_le (budget : ℕ) (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (column : Fin m) (p : Fin m → Option EvenWires)
    (hb : rows.card + substripLimit stage u ≤ budget) :
    score budget stage u scramble rows column p ≤ rows.card * letters * (2 * den) ^ budget := by
  unfold score cachedScore
  exact (Nat.mul_le_mul_left _ (cache_sum_le (p column) _ _ _ letters_eq
    (product_le stage scramble rows column p))).trans (weight_pow_le _ _ _ hb)

theorem block_exponent_le (stage : Fin 61) (u : ℕ)
    (rows : Finset (Fin m)) (hlen : rows.card ≤ substripWidth stage u) :
    rows.card + substripLimit stage u ≤ 11440 * u := by
  apply (Nat.add_le_add_right hlen _).trans
  unfold substripWidth substripLimit
  split_ifs <;> omega

end Rubik.Cube.Slotnet61.IntegerScores
