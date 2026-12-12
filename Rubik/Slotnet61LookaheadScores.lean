module

public import Rubik.Slotnet61LookaheadSelection
public import Rubik.Slotnet61IntegerScores
import all Rubik.Slotnet61IntegerScores
import all Rubik.Slotnet61IntegerSelection
import CslibFrontier.Computability.WordRAM.Defs
import Mathlib.Tactic

/-! Use one integer scale for the lookahead estimates. A row trial
replaces one factor of each cached product, and a column trial simply
selects a cached product. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Scores

open Finset ColumnConditionalExpectation
open IntegerScores (letters letters_eq cachedScore cast_weighted_sum cache_sum_le)

def den : ℕ := 16777216 * 16777217 * 51482970 * 63063000

def on : ℕ := 16777217 * (den / 16777216)
def inverse : ℕ := 16777216 * (den / 16777217)

def unset (i : Fin 61) : ℕ :=
  den + (den / (16777216 * (defaultParameters i).denominator)) * (defaultParameters i).numerator

theorem den_pos : 0 < den := by decide

theorem unset_pos (i : Fin 61) : 0 < unset i := den_pos.trans_le (Nat.le_add_right ..)

theorem unset_le (i : Fin 61) : unset i ≤ 2 * den :=
  (by decide : ∀ i : Fin 61, unset i ≤ 2 * den) i

theorem unset_cast (i : Fin 61) :
    (unset i : ℚ) = den * (1 + Selection.rateRat i / 16777216) := by
  have hp : 0 < (defaultParameters i).denominator := defaultBudget.denominator_pos i
  let D := 16777216 * (defaultParameters i).denominator
  have hd : D ∣ den := (by decide : ∀ i : Fin 61, 16777216 * (defaultParameters i).denominator ∣ den) i
  have hmult : den / D * D = den := Nat.div_mul_cancel hd
  have hrat : ((den / D : ℕ) : ℚ) = den / (16777216 * (defaultParameters i).denominator) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) hmult
  unfold unset
  push_cast
  change (den : ℚ) + ((den / D : ℕ) : ℚ) * (defaultParameters i).numerator =
    den * (1 + ((defaultParameters i).numerator : ℚ) / (defaultParameters i).denominator / 16777216)
  rw [hrat]
  ring

theorem on_cast : (on : ℚ) = den * Selection.tilt := by norm_num [on, den, Selection.tilt]

theorem inverse_cast : (inverse : ℚ) = den / Selection.tilt := by norm_num [inverse, den, Selection.tilt]

/-- A common score denominator for a strip. Its exponent is linear in
the encoded bit budget, even when the fixed block size is increased. -/
def exponent (u : ℕ) : ℕ := rowsPerBit * (defaultBits * u)

theorem exponent_bound {u b : ℕ} (h : defaultBits * u ≤ b) :
    exponent u ≤ rowsPerBit * b :=
  Nat.mul_le_mul_left _ h

theorem exponent_le {i : Fin 61} {h u : ℕ} (hh : h ≤ blockWidth i u) :
    h + blockLimit i u ≤ exponent u := by
  have hi := (by decide : ∀ i : Fin 61,
    (defaultParameters i).width + (defaultParameters i).limit ≤ rowsPerBit * defaultBits) i
  calc
    _ ≤ blockWidth i u + blockLimit i u := Nat.add_le_add_right hh _
    _ = ((defaultParameters i).width + (defaultParameters i).limit) * u := (Nat.add_mul ..).symm
    _ ≤ _ := by simpa only [exponent, Nat.mul_assoc] using Nat.mul_le_mul_right u hi

def multiplier (u : ℕ) : ℕ := letters * den ^ exponent u

def weight (u h cut : ℕ) : ℕ := h * inverse ^ cut * den ^ (exponent u - (h + cut))

noncomputable def factor {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61)
    (scramble : List (Move m)) (r c : Fin m) (b : EvenWires) (a : Option EvenWires) : ℕ :=
  a.elim (unset stage) (fun a => if Selection.pairBit policy stage scramble r c b a then on else den)

noncomputable def product {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (scramble : List (Move m)) (p : Fin m → Option EvenWires) (c : EvenWires) : ℕ :=
  ∏ r ∈ e.rows, factor policy e.stage scramble r e.column c (p r)

theorem product_unset {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (scramble : List (Move m)) (c : EvenWires) :
    product e policy scramble (fun _ => none) c = unset e.stage ^ e.rows.card := by
  simp [product, factor]

theorem product_cast {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (u : ℕ) (scramble : List (Move m)) (p : Fin m → Option EvenWires) (c : EvenWires) :
    (product e policy scramble p c : ℚ) =
      (den : ℚ) ^ e.rows.card * (e.event policy u scramble).product p c := by
  change (↑(∏ r ∈ e.rows, factor policy e.stage scramble r e.column c (p r)) : ℚ) =
    (den : ℚ) ^ e.rows.card * ∏ r ∈ e.rows, (e.event policy u scramble).rowFactor p c r
  rw [Nat.cast_prod, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro r hr
  cases hp : p r with
  | none =>
    simp only [factor, hp, Option.elim_none, Event.rowFactor, Selection.Column.event, Selection.event, unset_cast]
  | some a =>
    simp only [factor, hp, Option.elim_some, Event.rowFactor, Selection.Column.event, Selection.event]
    split <;> simp [on_cast]

/-- The cache update uses exact unsigned division by the old unset factor. -/
theorem product_replace {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (scramble : List (Move m)) (p : Fin m → Option EvenWires) (c a : EvenWires)
    {j : Fin m} (hj : j ∈ e.rows) (hp : p j = none) :
    product e policy scramble (Function.update p j (some a)) c =
      product e policy scramble p c / unset e.stage *
        factor policy e.stage scramble j e.column c (some a) := by
  simp only [product]
  rw [← prod_erase_mul _ _ hj, ← prod_erase_mul _ _ hj]
  simp only [Function.update_self, hp, factor, Option.elim_none, Option.elim_some,
    Nat.mul_div_cancel _ (unset_pos e.stage)]
  congr 1
  apply prod_congr rfl
  intro r hr
  rw [Function.update_of_ne (mem_erase.mp hr).1]

noncomputable def score {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (u : ℕ) (scramble : List (Move m)) (p : Fin m → Option EvenWires) : ℕ :=
  cachedScore (weight u e.rows.card (blockLimit e.stage u)) (p e.column)
    (product e policy scramble p)

theorem score_cast {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (u : ℕ) (scramble : List (Move m)) (p : Fin m → Option EvenWires)
    (hh : e.rows.card ≤ blockWidth e.stage u) :
    (score e policy u scramble p : ℚ) = multiplier u * (e.event policy u scramble).estimate p := by
  let h := e.rows.card
  let k := blockLimit e.stage u
  have hk : h + k ≤ exponent u := exponent_le hh
  have hp : (den : ℚ) ^ k * (den : ℚ) ^ (exponent u - (h + k)) *
      (den : ℚ) ^ h = (den : ℚ) ^ exponent u := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hw : (weight u h k : ℚ) * (den : ℚ) ^ h =
      (den : ℚ) ^ exponent u * (e.event policy u scramble).scale := by
    change _ = _ * ((h : ℚ) / Selection.tilt ^ k)
    simp only [weight, Nat.cast_mul, Nat.cast_pow, inverse_cast, div_pow]
    rw [← hp]
    ring
  rw [multiplier, Nat.cast_mul, Nat.cast_pow]
  exact cast_weighted_sum (p e.column) _ _ _ _ _ _ _ letters_eq hw (product_cast e policy u scramble p)


theorem product_le {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy)
    (scramble : List (Move m)) (p : Fin m → Option EvenWires) (c : EvenWires) :
    product e policy scramble p c ≤ (2 * den) ^ e.rows.card := by
  rw [product, ← prod_const]
  apply prod_le_prod
  intro r _
  unfold factor
  cases p r with
  | none => exact unset_le _
  | some a =>
    simp only [Option.elim_some]
    split
    · decide
    · exact Nat.le_mul_of_pos_left _ (by decide)

private theorem cap_power (u h k : ℕ) (hc : h + k ≤ exponent u) :
    weight u h k * (letters * (2 * den) ^ h) ≤ h * letters * (2 * den) ^ exponent u := by
  have hinv : inverse ≤ 2 * den := by decide
  have hd : den ≤ 2 * den := by omega
  unfold weight
  calc
    _ ≤ h * (2 * den) ^ k * (2 * den) ^ (exponent u - (h + k)) *
        (letters * (2 * den) ^ h) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinv _)) (Nat.pow_le_pow_left hd _))
    _ = h * letters * (2 * den) ^ exponent u := by
      have hp : k + (exponent u - (h + k)) + h = exponent u := by omega
      rw [← hp, pow_add _ (k + (exponent u - (h + k))) h,
        pow_add _ k (exponent u - (h + k))]
      -- Keep the occurrence of the exponent inside the truncating subtraction fixed.
      simp only [hp]
      ac_rfl

theorem score_le {m : ℕ} (e : Selection.Column m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (p : Fin m → Option EvenWires)
    (hh : e.rows.card ≤ blockWidth e.stage u) :
    score e policy u scramble p ≤ e.rows.card * letters * (2 * den) ^ exponent u := by
  unfold score cachedScore
  exact ((Nat.mul_le_mul_left _ (cache_sum_le _ _ _ _ letters_eq (product_le e policy scramble p))).trans
    (cap_power _ _ _ (exponent_le hh)))

noncomputable def incidentScore {m : ℕ} (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (es : List (Selection.Column m))
    (j : Fin m) (p : Fin m → Option EvenWires) : ℕ :=
  ((es.filter fun e => j = e.column ∨ j ∈ e.rows).map fun e => score e policy u scramble p).sum

theorem incidentScore_cast {m : ℕ} (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (es : List (Selection.Column m))
    (hh : ∀ e ∈ es, e.rows.card ≤ blockWidth e.stage u)
    (j : Fin m) (p : Fin m → Option EvenWires) :
    (incidentScore policy u scramble es j p : ℚ) =
      multiplier u * total (incident (es.map fun e => e.event policy u scramble) j) p := by
  unfold incidentScore total incident
  rw [List.filter_map]
  simp only [Event.support, mem_insert, Selection.Column.event, Selection.event, Function.comp_def,
    List.map_map, Nat.cast_list_sum, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact score_cast e policy u scramble p (hh e (List.mem_of_mem_filter he))

noncomputable def choose {m : ℕ} (policy : RoutingPolicy) (u : ℕ) (scramble : List (Move m))
    (es : List (Selection.Column m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (alphabet : List EvenWires) : EvenWires :=
  (alphabet.argmin (fun a => incidentScore policy u scramble es j (Function.update p j (some a)))).getD 1

theorem choose_eq {m : ℕ} (policy : RoutingPolicy) (u : ℕ) (scramble : List (Move m))
    (es : List (Selection.Column m)) (hh : ∀ e ∈ es, e.rows.card ≤ blockWidth e.stage u)
    (j : Fin m) (p : Fin m → Option EvenWires) (alphabet : List EvenWires) :
    choose policy u scramble es j p alphabet =
      bestChoice alphabet 1 (es.map fun e => e.event policy u scramble) p j := by
  unfold choose bestChoice
  congr 1
  apply IntegerScores.argmin_eq_of_lt
  intro a b
  have hp : (0 : ℚ) < multiplier u := by
    have hl : 0 < letters := by decide
    have hd := den_pos
    unfold multiplier
    positivity
  rw [← Nat.cast_lt (α := ℚ), incidentScore_cast _ _ _ _ hh, incidentScore_cast _ _ _ _ hh]
  exact mul_lt_mul_iff_of_pos_left hp

end Rubik.Cube.Slotnet61.Lookahead.Scores
