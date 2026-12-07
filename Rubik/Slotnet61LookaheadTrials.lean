module

public import Rubik.Slotnet61LookaheadWeightsRAM
public import Rubik.Slotnet61LookaheadGridSelection
public import Rubik.Slotnet61DepthSelection
public import Rubik.Slotnet61DepthIncidence
import all Rubik.Slotnet61TrialRAM
import all Rubik.Slotnet61LookaheadScores
import Mathlib.Tactic

/-! Identify the four-word trial records with the integer lookahead score. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Scores

open Finset Cslib.WordRAM IntegerScores

attribute [local irreducible] letters

def entryColumn {m : ℕ} (e : Entry m) : Selection.Column m :=
  ⟨e.stage, e.rows, e.column⟩

noncomputable def trial {m : ℕ} (e : Entry m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires) : TrialTerm :=
  let w := weight u e.rows.card (blockLimit e.stage u)
  if e.column = j then
    ⟨1, 1, letterWeight letters w (some a) c⟩
  else
    ⟨unset e.stage, factor policy e.stage scramble j e.column c (some a),
      letterWeight letters w (p e.column) c⟩

theorem trial_divisor_pos {m : ℕ} (e : Entry m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires) :
    0 < (trial e policy u scramble j p a c).divisor := by
  unfold trial
  split
  · exact Nat.one_pos
  · exact unset_pos _

theorem trial_weight {m : ℕ} (e : Entry m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires)
    (rank : EvenWires ≃ Fin letters) :
    (trial e policy u scramble j p a c).weight =
      ColumnTrialWeightsRAM.scaled letters (choiceCode rank (e.columnForTrial j p a))
        (rank c).val (weight u e.rows.card (blockLimit e.stage u)) := by
  rw [scaled_eq_letterWeight]
  by_cases hc : e.column = j
  · simp only [trial, Entry.columnForTrial, ite_eq_left hc]
  · simp only [trial, Entry.columnForTrial, ite_eq_right hc]

theorem trial_replacement {m : ℕ} (e : Entry m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires)
    (ht : e.touched j = true) (hc : e.column ∉ e.rows) (hp : p j = none) :
    product (entryColumn e) policy scramble p c / (trial e policy u scramble j p a c).divisor *
        (trial e policy u scramble j p a c).factor =
      product (entryColumn e) policy scramble (Function.update p j (some a)) c := by
  by_cases he : e.column = j
  · simp only [trial, ite_eq_left he, Nat.div_one, Nat.mul_one, product, entryColumn]
    apply prod_congr rfl
    intro r hr
    have hne : r ≠ j := fun hrj => hc ((hrj.trans he.symm) ▸ hr)
    rw [Function.update_of_ne hne]
  · have hj : j ∈ e.rows := by
      simp only [Entry.touched, decide_eq_true_eq] at ht
      exact ht.resolve_left (Ne.symm he)
    simp only [trial, ite_eq_right he]
    exact (product_replace (entryColumn e) policy scramble p c a hj hp).symm

theorem trial_sum {m : ℕ} (e : Entry m) (policy : RoutingPolicy) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (ht : e.touched j = true) (hc : e.column ∉ e.rows) (hp : p j = none) :
    (∑ c, (trial e policy u scramble j p a c).value (product (entryColumn e) policy scramble p c)) =
      score (entryColumn e) policy u scramble (Function.update p j (some a)) := by
  simp only [TrialTerm.value, trial_replacement e policy u scramble j p a _ ht hc hp]
  let p' := Function.update p j (some a)
  let w := weight u e.rows.card (blockLimit e.stage u)
  let f := product (entryColumn e) policy scramble p'
  have hw (c : EvenWires) : (trial e policy u scramble j p a c).weight =
      letterWeight letters w (p' e.column) c := by
    by_cases h : e.column = j
    · simp only [trial, p', h, ite_true, Function.update_self, w]
    · simp only [trial, ite_eq_right h, p', Function.update_of_ne h, w]
  simp only [hw]
  exact sum_letterWeight letters w (p' e.column) f

private theorem entryColumn_touched {m : ℕ} (j : Fin m) (e : Entry m) :
    e.touched j = decide (j = (entryColumn e).column ∨ j ∈ (entryColumn e).rows) := rfl

theorem entries_map {m u W : ℕ} (D : Finset (Fin m)) :
    (entries (blocks u W D)).map entryColumn = events u W D := by
  simp only [entries, events, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def, entryColumn]

theorem adjacent_map {m u W : ℕ} (D : Finset (Fin m)) (j : Fin m) :
    (adjacent (blocks u W D) j).map entryColumn =
      (events u W D).filter fun e => j = e.column ∨ j ∈ e.rows := by
  rw [← entries_map D, adjacent, List.filter_map]
  simp only [Function.comp_def, entryColumn_touched]

theorem adjacent_valid {m u W : ℕ} (D : Finset (Fin m)) (j : Fin m) {e : Entry m}
    (he : e ∈ adjacent (blocks u W D) j) : (entryColumn e).Valid u := by
  have he' := List.mem_map_of_mem (f := entryColumn) he
  rw [adjacent_map D j] at he'
  exact events_valid D (List.mem_of_mem_filter he')

theorem sum_trialList {m u W : ℕ} (D : Finset (Fin m)) (policy : RoutingPolicy)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (hp : p j = none) :
    ((trialList (blocks u W D) j).map fun (e, c) =>
      (trial e policy u scramble j p a c).value (product (entryColumn e) policy scramble p c)).sum =
      incidentScore policy u scramble (events u W D) j (Function.update p j (some a)) := by
  rw [incidentScore, ← adjacent_map D j, List.map_map]
  simp only [trialList, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  exact trial_sum e policy u scramble j p a (List.mem_filter.mp he).2
    (adjacent_valid D j he).1 hp

theorem adjacent_length_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    (adjacent (blocks u W D) j).length ≤ 122 * m := by
  apply (gridAdjacent_length_leFor selectionStages (fun i => blockWidth i u)
    (fun i => width_positive i hu) D j).trans
  exact Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 selectionStages_length)

def ceilingBits (m u : ℕ) : ℕ := 128 * (exponent u + 1) + 2 * ((m + 1).log2 + 1) + 1

def ceiling (m u : ℕ) : ℕ := 2 ^ ceilingBits m u

theorem ceiling_fits {m u w : ℕ} (hw : wordWidth m u ≤ w) : Fits w (ceiling m u) := by
  apply Nat.pow_lt_pow_right (by decide)
  unfold ceilingBits wordWidth at *
  omega

private theorem below_ceiling {m u x : ℕ}
    (hx : x ≤ 2 ^ 128 * (m + 1) ^ 2 * (2 * den) ^ exponent u) :
    x < ceiling m u := by
  let q := (m + 1).log2 + 1
  have hm : m + 1 ≤ 2 ^ q := ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le
  calc
    _ ≤ _ := hx
    _ ≤ 2 ^ 128 * (2 ^ q) ^ 2 * (2 ^ 128) ^ exponent u :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
        (Nat.pow_le_pow_left (by decide) _)
    _ = 2 ^ (128 * (exponent u + 1) + 2 * q) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ < ceiling m u := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem score_lt_ceiling {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (policy : RoutingPolicy) (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) :
    incidentScore policy u scramble (events u W D) j p < ceiling m u := by
  rw [incidentScore, ← adjacent_map D j, List.map_map]
  apply below_ceiling
  let es := adjacent (blocks u W D) j
  let cap := m * letters * (2 * den) ^ exponent u
  have h (e : Entry m) (he : e ∈ es) : score (entryColumn e) policy u scramble p ≤ cap := by
    have hcard := (card_le_univ e.rows).trans_eq (Fintype.card_fin m)
    exact (score_le (entryColumn e) policy u scramble p (adjacent_valid D j he).2.1).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard))
  calc
    _ ≤ (es.map fun _ => cap).sum := List.sum_le_sum h
    _ = es.length * cap := by simp
    _ ≤ (122 * m) * cap := Nat.mul_le_mul_right _ (adjacent_length_le hu D j)
    _ = (122 * letters) * m ^ 2 * (2 * den) ^ exponent u := by dsimp [cap]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold letters; decide)
      (Nat.pow_le_pow_left (Nat.le_succ m) _))

theorem product_fits {m u w : ℕ} (hw : wordWidth m u ≤ w) (e : Selection.Column m)
    (policy : RoutingPolicy) (scramble : List (Move m)) (p : Fin m → Option EvenWires) (c : EvenWires)
    (hh : e.rows.card ≤ blockWidth e.stage u) :
    Fits w (product e policy scramble p c) := by
  apply lt_trans (below_ceiling (u := u) (m := m) ?_) (ceiling_fits hw)
  have he : e.rows.card ≤ exponent u := (Nat.le_add_right ..).trans (exponent_le hh)
  exact (product_le e policy scramble p c).trans
    ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))

theorem trial_weight_fits {m u w : ℕ} (hw : wordWidth m u ≤ w) (e : Entry m)
    (policy : RoutingPolicy) (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (a c : EvenWires) (hh : e.rows.card ≤ blockWidth e.stage u) :
    Fits w (trial e policy u scramble j p a c).weight := by
  have hh' := (card_le_univ e.rows).trans_eq (Fintype.card_fin m)
  have hw₀ : weight u e.rows.card (blockLimit e.stage u) * letters ≤
      e.rows.card * letters * (2 * den) ^ exponent u := by
    apply le_trans _ (cap_power _ _ _ (exponent_le hh))
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hw₁ : weight u e.rows.card (blockLimit e.stage u) * letters ≤
      2 ^ 128 * (m + 1) ^ 2 * (2 * den) ^ exponent u := by
    apply hw₀.trans
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm e.rows.card letters]
    exact Nat.mul_le_mul (by unfold letters; decide) (hh'.trans
      ((Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))))
  have hletters : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have hweight (p' : Option EvenWires) :
      letterWeight letters (weight u e.rows.card (blockLimit e.stage u)) p' c ≤
        weight u e.rows.card (blockLimit e.stage u) * letters := by
    cases p' with
    | none => exact Nat.le_mul_of_pos_right _ hletters
    | some c' =>
      simp only [letterWeight, Option.elim_some]
      split <;> omega
  apply lt_trans (below_ceiling (m := m) (u := u) ?_) (ceiling_fits hw)
  apply le_trans _ hw₁
  by_cases he : e.column = j
  · simpa only [trial, ite_eq_left he] using hweight (some a)
  · simpa only [trial, ite_eq_right he] using hweight (p e.column)

end Rubik.Cube.Slotnet61.Lookahead.Scores
