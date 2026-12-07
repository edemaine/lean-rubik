module

public import Rubik.Slotnet61LookaheadBudget
public import Rubik.ColumnConditionalExpectation
public import Rubik.Slotnet61LocalRouting
import Mathlib.Tactic

/-! Derandomize the sparse lookahead stages with conditional expectations.
A column event depends on its own permutation and the rows in its block. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Selection

open Finset ColumnConditionalExpectation

set_option linter.concreteInstances false

variable [BlockBudget]

def rateRat (i : Fin 61) : ℚ :=
  ((parameters i).numerator : ℚ) / (parameters i).denominator

theorem rateRat_cast (i : Fin 61) : (rateRat i : ℝ) = rate i := by
  simp only [rateRat, rate, Rat.cast_div, Rat.cast_natCast]

def tilt : ℚ := 16777217 / 16777216

def decay : ℚ := 72057594037927935 / 72057594037927936

noncomputable def pairBit {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61)
    (scramble : List (Move m)) (r c : Fin m) (b a : EvenWires) : Bool :=
  rareEvent policy stage
    (reachableColoring c.succ r.succ (scramble ++ sampleRows (pairChoices r c a b)))

theorem pairBit_eq {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61)
    (scramble : List (Move m)) (r c : Fin m) (hne : r ≠ c) (p : Fin m → EvenWires) :
    rareEvent policy stage (reachableColoring c.succ r.succ (scramble ++ sampleRows p)) =
      pairBit policy stage scramble r c (p c) (p r) := by
  unfold pairBit
  rw [localColoring_eq scramble r c hne p, localColoring_eq scramble r c hne (pairChoices r c (p r) (p c))]
  simp [pairChoices, hne.symm]

theorem pairBit_rate {m : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (stage : Fin 61) (hs : (parameters stage).limit < (parameters stage).width)
    (scramble : List (Move m)) (r c : Fin m) (hne : r ≠ c) (b : EvenWires) :
    ((univ.filter fun a => pairBit policy stage scramble r c b a).card : ℝ) ≤
      rate stage * Fintype.card EvenWires := by
  obtain ⟨test, htest, happly⟩ := test_given_column (rareEvent policy stage) (rate stage)
    (rates stage hs) r c hne (execute scramble solved) (reachableColoring c.succ r.succ scramble) rfl b
  have he : pairBit policy stage scramble r c b = test := by
    funext a
    let p := pairChoices r c a b
    unfold pairBit
    have hc : p c = b := by simp [p, pairChoices, hne.symm]
    have hr : p r = a := by simp [p, pairChoices]
    calc
      _ = test (p r) := by
        apply happly p hc
        change faceIndex ∘ orbitColor c.succ r.succ (execute (scramble ++ sampleRows p) solved) = _
        unfold execute
        rw [eval_append]
        rfl
      _ = test a := congrArg test hr
  simpa only [he] using htest

theorem mean_pair_le {m : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (stage : Fin 61) (hs : (parameters stage).limit < (parameters stage).width)
    (scramble : List (Move m)) (r c : Fin m) (hne : r ≠ c) (b : EvenWires) :
    ColumnConditionalExpectation.mean (fun a => if pairBit policy stage scramble r c b a then tilt else 1) ≤
      1 + rateRat stage / 16777216 := by
  let test := pairBit policy stage scramble r c b
  have hcnt : ((univ.filter fun a => test a).card : ℚ) ≤ rateRat stage * Fintype.card EvenWires := by
    have h := pairBit_rate rates stage hs scramble r c hne b
    rw [← rateRat_cast] at h
    exact_mod_cast h
  have hn : 0 < (Fintype.card EvenWires : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card EvenWires)
  change ColumnConditionalExpectation.mean (fun a => if test a then tilt else 1) ≤ _
  have he (a : EvenWires) : (if test a then tilt else 1) =
      1 + (if test a then (1 / 16777216 : ℚ) else 0) := by split <;> norm_num [tilt]
  simp_rw [he]
  unfold ColumnConditionalExpectation.mean
  rw [sum_add_distrib, sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, card_univ]
  apply (div_le_iff₀ hn).mpr
  linarith

noncomputable def event {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61) (u : ℕ)
    (scramble : List (Move m)) (rows : Finset (Fin m)) (col : Fin m) : Event (Fin m) EvenWires where
  column := col
  rows := rows
  factor r b a := if pairBit policy stage scramble r col b a then tilt else 1
  unset := 1 + rateRat stage / 16777216
  scale := rows.card / tilt ^ blockLimit stage u

theorem event_valid {m : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (stage : Fin 61) (hs : (parameters stage).limit < (parameters stage).width)
    (u : ℕ) (scramble : List (Move m)) (rows : Finset (Fin m)) (col : Fin m) (hc : col ∉ rows) :
    (event policy stage u scramble rows col).WellFormed ∧
      (event policy stage u scramble rows col).AverageBound := by
  have hr : 0 ≤ rateRat stage := by unfold rateRat; positivity
  have ht : 0 < tilt := by norm_num [tilt]
  refine ⟨⟨hc, by dsimp [event]; positivity, by dsimp [event]; positivity, ?_⟩, ?_⟩
  · intro r a b
    dsimp [event]
    split <;> positivity
  · intro r hr' b
    exact mean_pair_le rates stage hs scramble r col (fun h => hc (h ▸ hr')) b

theorem event_initial_le {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61) (u : ℕ)
    (scramble : List (Move m)) (rows : Finset (Fin m)) (col : Fin m)
    (hlen : rows.card ≤ blockWidth stage u) :
    (event policy stage u scramble rows col).estimate (fun _ => none) ≤ rows.card * decay ^ u := by
  rw [Event.estimate_empty]
  change rows.card / tilt ^ blockLimit stage u * (1 + rateRat stage / 16777216) ^ rows.card ≤ _
  have h : (1 + rateRat stage / 16777216) ^ rows.card / tilt ^ blockLimit stage u ≤ decay ^ u := by
    apply (Rat.cast_le (K := ℝ)).mp
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, rateRat_cast,
      tilt, decay]
    have he : (16777217 / 16777216 - 1 : ℝ) * rate stage = rate stage / 16777216 := by ring
    simpa only [he] using rarity_decay stage u rows.card hlen
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)


/-- An overweight column costs at most the estimate after all permutations
have been assigned. -/
theorem event_pays {m : ℕ} (policy : RoutingPolicy) (stage : Fin 61) (u : ℕ)
    (scramble : List (Move m)) (rows : Finset (Fin m)) (col : Fin m)
    (hc : col ∉ rows) (p : Fin m → EvenWires) :
    (if blockLimit stage u < (rows.filter fun r =>
      rareEvent policy stage (reachableColoring col.succ r.succ (scramble ++ sampleRows p))).card
      then (rows.card : ℚ) else 0) ≤ (event policy stage u scramble rows col).estimate (some ∘ p) := by
  let test (r : Fin m) := rareEvent policy stage
    (reachableColoring col.succ r.succ (scramble ++ sampleRows p))
  have hprod :
      (∏ r ∈ rows, (event policy stage u scramble rows col).factor r (p col) (p r)) =
        tilt ^ (rows.filter fun r => test r).card := by
    calc
      _ = ∏ r ∈ rows, if test r then tilt else 1 := by
        apply prod_congr rfl
        intro r hr
        dsimp [event, test]
        rw [← pairBit_eq policy stage scramble r col (fun h => hc (h ▸ hr)) p]
      _ = _ := by rw [prod_ite]; simp
  rw [Event.estimate_full]
  change _ ≤ (event policy stage u scramble rows col).scale *
    ∏ r ∈ rows, (event policy stage u scramble rows col).factor r (p col) (p r)
  rw [hprod]
  change (if blockLimit stage u < (rows.filter fun r => test r).card then (rows.card : ℚ) else 0) ≤
    rows.card / tilt ^ blockLimit stage u * tilt ^ (rows.filter fun r => test r).card
  have ht : (1 : ℚ) ≤ tilt := by norm_num [tilt]
  split
  · rename_i h
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have hp := pow_le_pow_right₀ ht h.le
    have hpos : 0 < tilt ^ blockLimit stage u := pow_pos (zero_lt_one.trans_le ht) _
    have hq : (1 : ℚ) ≤ tilt ^ (rows.filter fun r => test r).card / tilt ^ blockLimit stage u :=
      (le_div_iff₀ hpos).mpr (by simpa only [one_mul] using hp)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (show (0 : ℚ) ≤ rows.card by positivity)
  · have : (0 : ℚ) < tilt := zero_lt_one.trans_le ht
    positivity

structure Column (m : ℕ) where
  stage : Fin 61
  rows : Finset (Fin m)
  column : Fin m

def Column.Valid {m : ℕ} (e : Column m) (u : ℕ) : Prop :=
  e.column ∉ e.rows ∧ e.rows.card ≤ blockWidth e.stage u ∧
    (parameters e.stage).limit < (parameters e.stage).width

noncomputable def Column.event {m : ℕ} (e : Column m) (policy : RoutingPolicy)
    (u : ℕ) (scramble : List (Move m)) : Event (Fin m) EvenWires :=
  Selection.event policy e.stage u scramble e.rows e.column

noncomputable def Column.overweight {m : ℕ} (e : Column m) (policy : RoutingPolicy)
    (u : ℕ) (scramble : List (Move m)) (p : Fin m → EvenWires) : ℚ :=
  if blockLimit e.stage u < (e.rows.filter fun r =>
    rareEvent policy e.stage (reachableColoring e.column.succ r.succ (scramble ++ sampleRows p))).card
  then e.rows.card else 0

noncomputable def chooseRows {m : ℕ} (policy : RoutingPolicy) (u : ℕ) (scramble : List (Move m))
    (es : List (Column m)) (alphabet : List EvenWires) : Fin m → EvenWires :=
  assignment alphabet 1 (es.map fun e => e.event policy u scramble) (List.finRange m)

/-- The probability computation in the move proof can be replaced by a
deterministic greedy minimization over the fixed permutation alphabet. -/
theorem chooseRows_pays {m : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (u : ℕ) (scramble : List (Move m)) (es : List (Column m))
    (hv : ∀ e ∈ es, e.Valid u) (alphabet : List EvenWires) (ha : ∀ a, a ∈ alphabet) :
    let p := chooseRows policy u scramble es alphabet
    (es.map fun e => e.overweight policy u scramble p).sum ≤
      (es.map fun e => (e.rows.card : ℚ)).sum * decay ^ u := by
  let events := es.map fun e => e.event policy u scramble
  let p := chooseRows policy u scramble es alphabet
  have hval : ∀ v ∈ events, v.WellFormed ∧ v.AverageBound := by
    intro v h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact event_valid rates e.stage (hv e he).2.2 u scramble e.rows e.column (hv e he).1
  have hg := assignment_le alphabet 1 ha events hval (List.finRange m) List.mem_finRange
  change total events (some ∘ p) ≤ total events (fun _ => none) at hg
  change (es.map fun e => e.overweight policy u scramble p).sum ≤ _
  calc
    _ ≤ total events (some ∘ p) := by
      simp only [total, events, List.map_map]
      apply List.sum_le_sum
      intro e he
      exact event_pays policy e.stage u scramble e.rows e.column (hv e he).1 p
    _ ≤ total events (fun _ => none) := hg
    _ ≤ _ := by
      simp only [total, events, List.map_map, ← List.sum_map_mul_right]
      apply List.sum_le_sum
      intro e he
      exact event_initial_le policy e.stage u scramble e.rows e.column (hv e he).2.1

end Rubik.Cube.Slotnet61.Lookahead.Selection
