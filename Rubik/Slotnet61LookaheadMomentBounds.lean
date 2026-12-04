module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Bound the failure of every proposal from low-order intersections.
For a cost threshold, a failure means that a proposal exceeds the threshold.
The count of inputs on which all proposals fail is the upper tail of the
minimum cost. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset

variable {X I : Type*} [Fintype X] [Fintype I]

/-- The binomial moment of the failure count is the sum of intersections
over subsets of distinct proposals. This also applies to weighted inputs. -/
theorem failure_moment_eq_intersections (weight : X → Nat) (fails : X → I → Bool) (d : Nat) :
    (∑ x : X, weight x * (univ.filter (fun i => fails x i)).card.choose d) =
      ∑ q ∈ (univ : Finset I).powersetCard d,
        ∑ x ∈ univ with ∀ i ∈ q, fails x i = true, weight x := by
  classical
  have hp (x : X) :
      ((univ.filter (fun i : I => fails x i)).powersetCard d) =
        ((univ : Finset I).powersetCard d).filter (fun q => ∀ i ∈ q, fails x i = true) := by
    ext q
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨h, hcard⟩
      exact ⟨hcard, fun i hi => (mem_filter.mp (h hi)).2⟩
    · rintro ⟨hcard, h⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩, hcard⟩
  simp_rw [← card_powersetCard, hp, card_filter, mul_sum, mul_ite, mul_one, mul_zero, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro x _
  by_cases h : ∀ i ∈ q, fails x i = true <;> simp [h]

/-- A polynomial majorant of the all-fail indicator bounds that event
using only the corresponding binomial moments of the number of failed
proposals. Coefficients can be signed. -/
theorem all_fail_le_moments (weight : X → Nat) (fails : X → I → Bool)
    (terms : Finset Nat) (coefficient : Nat → ℤ) (denominator : ℤ)
    (majorant : ∀ n : Nat, n ≤ Fintype.card I →
      (if n = Fintype.card I then denominator else 0) ≤
        ∑ j ∈ terms, coefficient j * (n.choose j : ℤ)) :
    denominator * (∑ x ∈ univ with ∀ i, fails x i = true, (weight x : ℤ)) ≤
      ∑ j ∈ terms, coefficient j *
        (∑ x : X, (weight x : ℤ) * ((univ.filter (fun i => fails x i)).card.choose j : ℤ)) := by
  classical
  have hall (x : X) :
      (univ.filter (fun i => fails x i)).card = Fintype.card I ↔ ∀ i, fails x i = true := by
    rw [← card_univ, card_filter_eq_iff]
    exact ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
  calc
    _ = ∑ x : X, (weight x : ℤ) *
        (if (univ.filter (fun i => fails x i)).card = Fintype.card I then denominator else 0) := by
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : ∀ i, fails x i = true
      · simp [h, mul_comm]
      · simp [h, mt (hall x).1 h]
    _ ≤ ∑ x : X, (weight x : ℤ) *
        (∑ j ∈ terms, coefficient j * ((univ.filter (fun i => fails x i)).card.choose j : ℤ)) := by
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (majorant _ (card_filter_le _ _)) (Int.natCast_nonneg _)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      ring

/-- Products of quadratics with consecutive integer roots give nonnegative
majorants. The roots can be chosen separately for each proposal count and
cost threshold. -/
theorem consecutive_roots_majorant (hits total : Nat) (roots : Finset Nat) (odd : Bool) :
    let value (n : Nat) : ℤ := (if odd then (n : ℤ) else 1) *
      ∏ r ∈ roots, ((n : ℤ) - r) * ((n : ℤ) - r - 1)
    (if hits = total then value total else 0) ≤ value hits := by
  dsimp only
  split
  · next h => subst hits; rfl
  · apply mul_nonneg
    · cases odd <;> simp
    · apply prod_nonneg
      intro r _
      by_cases h : (hits : ℤ) ≤ r
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)

/-- A bounded natural cost is the sum of its strict upper-tail indicators.
For the minimum cost over proposals, each tail is an all-fail count. -/
theorem sum_cost_eq_tail_counts (weight cost : X → Nat) (cap : Nat)
    (hcap : ∀ x, cost x ≤ cap) :
    (∑ x : X, weight x * cost x) =
      ∑ b ∈ range cap, ∑ x ∈ univ with b < cost x, weight x := by
  have h (x : X) : cost x = ∑ b ∈ range cap, if b < cost x then 1 else 0 := by
    rw [← sum_filter]
    have eq : (range cap).filter (· < cost x) = range (cost x) := by
      ext b
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun hb => hb.trans_le (hcap x)
    rw [eq]
    simp
  conv_lhs => enter [2, x]; rw [h x]
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero, sum_filter]
  exact sum_comm

/-- Summing the cheapest proposal's cost only needs threshold failure
counts. Any tie-breaking rule gives the same sum. -/
theorem sum_cheapest_cost_eq_all_fail (weight : X → Nat) (cost : X → I → Nat)
    (choose : X → I) (cap : Nat) (hcap : ∀ x, cost x (choose x) ≤ cap)
    (hmin : ∀ x i, cost x (choose x) ≤ cost x i) :
    (∑ x : X, weight x * cost x (choose x)) =
      ∑ b ∈ range cap, ∑ x ∈ univ with ∀ i, b < cost x i, weight x := by
  have h (x : X) (b : Nat) : b < cost x (choose x) ↔ ∀ i, b < cost x i :=
    ⟨fun hb i => hb.trans_le (hmin x i), fun hb => hb (choose x)⟩
  simpa only [h] using sum_cost_eq_tail_counts weight (fun x => cost x (choose x)) cap hcap

/-- A stratum may have a different set of available proposals at each
input. Its moments only use the failures among the available proposals.
The proof applies to any common denominator for the polynomial majorants. -/
theorem cheapest_cost_le_stratified_moments [DecidableEq I]
    (weight : X → Nat) (cost : X → I → Nat) (eligible : X → Finset I)
    (choose : X → I) (cap : Nat) (hcap : ∀ x, cost x (choose x) ≤ cap)
    (hchosen : ∀ x, choose x ∈ eligible x)
    (hmin : ∀ x i, i ∈ eligible x → cost x (choose x) ≤ cost x i)
    (terms : Nat → Finset Nat) (coefficient : Nat → Nat → Nat → ℤ) (denominator : ℤ)
    (majorant : ∀ b < cap, ∀ m ≤ Fintype.card I, ∀ n ≤ m,
      (if n = m then denominator else 0) ≤ ∑ j ∈ terms m, coefficient b m j * (n.choose j : ℤ)) :
    let moment (b m j : Nat) : ℤ :=
      ∑ x ∈ univ with (eligible x).card = m,
        (weight x : ℤ) * (((eligible x).filter fun i => b < cost x i).card.choose j : ℤ)
    denominator * (∑ x : X, (weight x : ℤ) * (cost x (choose x) : ℤ)) ≤
      ∑ b ∈ range cap, ∑ m ∈ range (Fintype.card I + 1),
        ∑ j ∈ terms m, coefficient b m j * moment b m j := by
  classical
  let fails (b : Nat) (x : X) := ((eligible x).filter fun i => b < cost x i).card
  have hall (b : Nat) (x : X) : fails b x = (eligible x).card ↔ b < cost x (choose x) := by
    dsimp only [fails]
    rw [card_filter_eq_iff]
    exact ⟨fun h => h _ (hchosen x), fun h i hi => h.trans_le (hmin x i hi)⟩
  have hsize (x : X) : (eligible x).card ≤ Fintype.card I := card_le_univ _
  have hsum := congrArg (fun z : Nat => (z : ℤ))
    (sum_cost_eq_tail_counts weight (fun x => cost x (choose x)) cap hcap)
  push_cast at hsum
  rw [hsum, mul_sum]
  apply sum_le_sum
  intro b hb
  rw [mul_sum, sum_filter]
  rw [← sum_fiberwise_of_maps_to (g := fun x => (eligible x).card)
    (t := range (Fintype.card I + 1)) (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (hsize x)))]
  apply sum_le_sum
  intro m hm
  calc
    _ ≤ ∑ x ∈ univ with (eligible x).card = m, (weight x : ℤ) *
        ∑ j ∈ terms m, coefficient b m j * ((fails b x).choose j : ℤ) := by
      apply sum_le_sum
      intro x hx
      have he := (mem_filter.mp hx).2
      have h := majorant b (mem_range.mp hb) m (Nat.le_of_lt_succ (mem_range.mp hm))
        (fails b x) ((card_filter_le _ _).trans_eq he)
      simp only [← he, hall b x] at h
      have h' := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (weight x))
      simpa only [he, mul_ite, mul_zero, mul_comm denominator] using h'
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro x _
      dsimp [fails]
      ring

/-- In the routing census, the first palette determines eligibility while
the tail mask determines the failure of each eligible proposal. For any
moment order, count the palettes and tail masks independently for each
subset of proposals. -/
theorem stratified_moment_eq_palette_mul_mask {A P B I : Type*}
    [Fintype A] [Fintype P] [Fintype B] [Fintype I] [DecidableEq I]
    (weight : A → P → Nat) (eligible : A → P → Finset I)
    (fails : A → B → I → Bool) (m d : Nat) :
    (∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
      ∑ b : B, weight a p * ((eligible a p).filter fun i => fails a b i = true).card.choose d) =
    ∑ a : A, ∑ q ∈ (univ : Finset I).powersetCard d,
      (∑ p ∈ univ with (eligible a p).card = m ∧ q ⊆ eligible a p, weight a p) *
      (univ.filter fun b : B => ∀ i ∈ q, fails a b i = true).card := by
  classical
  apply sum_congr rfl
  intro a _
  have h (p : P) (b : B) : (((eligible a p).filter fun i => fails a b i = true).powersetCard d) =
      ((univ : Finset I).powersetCard d).filter (fun q =>
        q ⊆ eligible a p ∧ ∀ i ∈ q, fails a b i = true) := by
    ext q
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    exact ⟨fun ⟨h, hd⟩ => ⟨hd, fun i hi => (mem_filter.mp (h hi)).1,
      fun i hi => (mem_filter.mp (h hi)).2⟩,
      fun ⟨hd, hq, hf⟩ => ⟨fun i hi => mem_filter.mpr ⟨hq hi, hf i hi⟩, hd⟩⟩
  simp_rw [← card_powersetCard, h, card_filter, mul_sum]
  rw [← sum_comm]
  conv_lhs => enter [2, b]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro b _
  rw [sum_filter, sum_mul]
  simp only [sum_filter, mul_ite, mul_one, mul_zero]
  apply sum_congr rfl
  intro p _
  by_cases hp : (eligible a p).card = m ∧ q ⊆ eligible a p
  · simp [hp.1, hp.2]
  · by_cases hm : (eligible a p).card = m
    · have hq : ¬ q ⊆ eligible a p := fun hq => hp ⟨hm, hq⟩
      simp [hm, hq]
    · simp [hm]

/-- A pool of thresholds can be tallied once per relative intersection.
The palette factor is shared by all thresholds in the pool. -/
theorem pooled_moment_eq_palette_mul_thresholds {A P B I : Type*}
    [Fintype A] [Fintype P] [Fintype B] [Fintype I] [DecidableEq I]
    (weight : A → P → Nat) (eligible : A → P → Finset I)
    (cost : A → B → I → Nat) (thresholds : Finset Nat) (m d : Nat) :
    (∑ t ∈ thresholds, ∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
      ∑ b : B, weight a p * ((eligible a p).filter fun i => t < cost a b i).card.choose d) =
    ∑ a : A, ∑ q ∈ (univ : Finset I).powersetCard d,
      (∑ p ∈ univ with (eligible a p).card = m ∧ q ⊆ eligible a p, weight a p) *
      (∑ b : B, (thresholds.filter fun t => ∀ i ∈ q, t < cost a b i).card) := by
  classical
  have factor (t : Nat) := stratified_moment_eq_palette_mul_mask weight eligible
    (fun a b i => decide (t < cost a b i)) m d
  simp only [decide_eq_true_eq] at factor
  simp_rw [factor]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  congr 1
  simp_rw [card_filter]
  exact sum_comm

/-- First moments have no relative-permutation data. Accumulate the weight
of each proposal label before applying its tail-atlas count. -/
theorem stratified_first_moment_eq_label_masses {A P B I T : Type*}
    [Fintype A] [Fintype P] [Fintype B] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T]
    (weight : A → P → Nat) (eligible : A → P → Finset I) (label : A → I → T)
    (tail : T → B → Bool) (transport : A → I → Equiv.Perm B) (m : Nat) :
    (∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
      ∑ b : B, weight a p *
        ((eligible a p).filter fun i => tail (label a i) (transport a i b) = true).card) =
    ∑ t : T, (univ.filter fun b : B => tail t b = true).card *
      ∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
        weight a p * ((eligible a p).filter fun i => label a i = t).card := by
  classical
  let atlas (t : T) := (univ.filter fun b : B => tail t b = true).card
  let palette (t : T) (a : A) (p : P) := ((eligible a p).filter fun i => label a i = t).card
  have row (a : A) (p : P) :
      (∑ b : B, weight a p *
        ((eligible a p).filter fun i => tail (label a i) (transport a i b) = true).card) =
      ∑ t : T, atlas t * (weight a p * palette t a p) := by
    calc
      _ = ∑ i ∈ eligible a p, weight a p * atlas (label a i) := by
        simp only [atlas, card_filter, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        exact Fintype.sum_equiv (transport a i) _ _ (fun _ => rfl)
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to (g := label a) (t := (univ : Finset T))
          (fun _ _ => mem_univ _)]
        apply sum_congr rfl
        intro t _
        calc
          _ = ∑ i ∈ (eligible a p).filter (fun i => label a i = t), weight a p * atlas t := by
            apply sum_congr rfl
            intro i hi
            rw [(mem_filter.mp hi).2]
          _ = _ := by
            rw [sum_const, nsmul_eq_mul]
            change palette t a p * (weight a p * atlas t) = _
            ac_rfl
  simp only [row]
  change (∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
    ∑ t : T, atlas t * (weight a p * palette t a p)) = _
  conv_lhs => enter [2, a]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  change (∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
    atlas t * (weight a p * palette t a p)) = atlas t *
      ∑ a : A, ∑ p ∈ univ with (eligible a p).card = m, weight a p * palette t a p
  simp only [mul_sum]

/-- In the first moment the weighted eligibility masses can be reused for
every threshold in a pool. -/
theorem pooled_first_moment_eq_label_masses {A P B I T : Type*}
    [Fintype A] [Fintype P] [Fintype B] [Fintype I] [DecidableEq I]
    [Fintype T] [DecidableEq T]
    (weight : A → P → Nat) (eligible : A → P → Finset I) (label : A → I → T)
    (tail : Nat → T → B → Bool) (transport : A → I → Equiv.Perm B)
    (thresholds : Finset Nat) (m : Nat) :
    (∑ t ∈ thresholds, ∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
      ∑ b : B, weight a p *
        ((eligible a p).filter fun i => tail t (label a i) (transport a i b) = true).card) =
    ∑ j : T, (∑ t ∈ thresholds, (univ.filter fun b : B => tail t j b = true).card) *
      ∑ a : A, ∑ p ∈ univ with (eligible a p).card = m,
        weight a p * ((eligible a p).filter fun i => label a i = j).card := by
  classical
  simp_rw [stratified_first_moment_eq_label_masses weight eligible label _ transport m]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]

/-- Charge a price increase only to inputs that have failed every preceding
offer. Each removed input needs a successful route at the current price. -/
theorem sum_cost_le_screened_offers {P : Type*} [Fintype P] [DecidableEq P]
    (weight cost : P → Nat) (remaining : Nat → Finset P) (price : Nat → Nat) (n : Nat)
    (initial : remaining 0 = univ)
    (nested : ∀ i < n, remaining (i + 1) ⊆ remaining i)
    (increasing : ∀ i < n, price i ≤ price (i + 1))
    (accepted : ∀ i < n, ∀ p ∈ remaining i, p ∉ remaining (i + 1) → cost p ≤ price i)
    (fallback : ∀ p ∈ remaining n, cost p ≤ price n) :
    (∑ p : P, weight p * cost p) ≤
      price 0 * (∑ p : P, weight p) +
        ∑ i ∈ range n, (price (i + 1) - price i) * (∑ p ∈ remaining (i + 1), weight p) := by
  let billed (i : Nat) := ∑ p : P, weight p * (if p ∈ remaining i then price i else cost p)
  let charge (i : Nat) := (price (i + 1) - price i) * (∑ p ∈ remaining (i + 1), weight p)
  have start : billed 0 = price 0 * ∑ p : P, weight p := by
    simp only [billed, initial, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun p _ => mul_comm _ _
  have step (i : Nat) (hi : i < n) : billed (i + 1) ≤ billed i + charge i := by
    have read : (∑ p ∈ remaining (i + 1), weight p) =
        ∑ p : P, if p ∈ remaining (i + 1) then weight p else 0 := by
      rw [← sum_filter]
      simp
    simp only [billed, charge]
    rw [read, mul_sum, ← sum_add_distrib]
    simp only [mul_ite, mul_zero]
    apply sum_le_sum
    intro p _
    by_cases next : p ∈ remaining (i + 1)
    · have now := nested i hi next
      simp only [next, now, ite_true, mul_comm (price (i + 1) - price i) (weight p),
        ← mul_add, Nat.add_sub_of_le (increasing i hi)]
      rfl
    · by_cases now : p ∈ remaining i
      · simpa only [next, now, ite_false, ite_true, add_zero] using
          Nat.mul_le_mul_left (weight p) (accepted i hi p now next)
      · simp [next, now]
  have through (k : Nat) (hk : k ≤ n) : billed k ≤ billed 0 + ∑ i ∈ range k, charge i := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      exact (step i (Nat.lt_of_succ_le hk)).trans (Nat.add_le_add_right (ih (Nat.le_of_succ_le hk)) _)
  have final : (∑ p : P, weight p * cost p) ≤ billed n := by
    apply sum_le_sum
    intro p _
    by_cases live : p ∈ remaining n
    · simpa only [live, ite_true] using Nat.mul_le_mul_left (weight p) (fallback p live)
    · simp [live]
  exact final.trans (by simpa only [start, charge] using through n le_rfl)


/-- Two offers with a universal fallback require only the missed-palette
count of the first offer and the intersection of the two missed sets. -/
theorem sum_cost_le_two_offers {P : Type*} [Fintype P] [DecidableEq P]
    (cost : P → Nat) (badFirst badSecond : Finset P) (first second fallback : Nat)
    (ordered : first ≤ second) (cap : second ≤ fallback)
    (first_valid : ∀ p ∉ badFirst, cost p ≤ first)
    (second_valid : ∀ p ∉ badSecond, cost p ≤ second)
    (fallback_valid : ∀ p, cost p ≤ fallback) :
    (∑ p : P, cost p) ≤
      Fintype.card P * first +
        ((second - first) * badFirst.card + (fallback - second) * (badFirst ∩ badSecond).card) := by
  let remaining : Nat → Finset P
    | 0 => univ
    | 1 => badFirst
    | _ => badFirst ∩ badSecond
  let price : Nat → Nat
    | 0 => first
    | 1 => second
    | _ => fallback
  have subset (i : Nat) (hi : i < 2) : remaining (i + 1) ⊆ remaining i := by
    interval_cases i
    · exact subset_univ _
    · exact inter_subset_left
  have monotone (i : Nat) (hi : i < 2) : price i ≤ price (i + 1) := by
    interval_cases i <;> assumption
  have accepts (i : Nat) (hi : i < 2) (p : P) (hp : p ∈ remaining i)
      (done : p ∉ remaining (i + 1)) : cost p ≤ price i := by
    interval_cases i
    · exact first_valid p done
    · exact second_valid p (fun bad => done (mem_inter.mpr ⟨hp, bad⟩))
  have h := sum_cost_le_screened_offers (fun _ => 1) cost remaining price 2 rfl
    subset monotone accepts (fun p _ => fallback_valid p)
  simpa only [one_mul, sum_const, nsmul_eq_mul, Nat.mul_one, card_univ, sum_range_succ,
    range_zero, sum_empty, zero_add, remaining, price, Nat.cast_id, Nat.mul_comm first] using h


/-- On a cell with two fixed route offers, the price is linear in the sum
of each route's scores on the cell. The second route is used only where
the first misses and the second succeeds. -/
theorem sum_cost_le_two_offer_cell {P Y : Type*} [Fintype P] [DecidableEq P]
    (cost : Y → P → Nat) (cell : Finset Y)
    (badFirst badSecond : Finset P) (first second : Y → Nat) (penalty : Nat)
    (first_valid : ∀ y ∈ cell, ∀ p ∉ badFirst, cost y p ≤ first y)
    (second_valid : ∀ y ∈ cell, ∀ p ∉ badSecond, cost y p ≤ second y)
    (fallback_valid : ∀ y ∈ cell, ∀ p ∈ badFirst ∩ badSecond, cost y p ≤ first y + penalty) :
    (∑ y ∈ cell, ∑ p : P, cost y p) ≤
      (Fintype.card P - (badFirst \ badSecond).card) * (∑ y ∈ cell, first y) +
        (badFirst \ badSecond).card * (∑ y ∈ cell, second y) +
        (badFirst ∩ badSecond).card * (cell.card * penalty) := by
  classical
  let switch := badFirst \ badSecond
  let missed := badFirst ∩ badSecond
  have eqSwitch : (univ.filter fun p : P => p ∈ switch) = switch := by simp
  have eqStay : (univ.filter fun p : P => p ∉ switch) = univ \ switch := by ext; simp
  have eqMissed : (univ.filter fun p : P => p ∈ missed) = missed := by simp
  have pointwise (y : Y) (hy : y ∈ cell) :
      (∑ p : P, cost y p) ≤
        (Fintype.card P - switch.card) * first y + switch.card * second y +
          missed.card * penalty := by
    calc
      _ ≤ ∑ p : P, ((if p ∈ switch then second y else first y) +
          (if p ∈ missed then penalty else 0)) := by
        apply sum_le_sum
        intro p _
        by_cases a : p ∈ badFirst <;> by_cases b : p ∈ badSecond
        · simpa only [switch, missed, mem_sdiff, mem_inter, a, b, true_and, not_true_eq_false,
            ite_false, ite_true] using fallback_valid y hy p (mem_inter.mpr ⟨a, b⟩)
        · simpa [switch, missed, a, b] using second_valid y hy p b
        · simpa [switch, missed, a, b] using first_valid y hy p a
        · simpa [switch, missed, a, b] using first_valid y hy p a
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        rw [sum_ite, eqSwitch, eqStay, eqMissed, sum_const, sum_const, sum_const,
          card_sdiff_of_subset (subset_univ switch), card_univ]
        simp only [nsmul_eq_mul, Nat.cast_id]
        ring
  change _ ≤ (Fintype.card P - switch.card) * (∑ y ∈ cell, first y) +
    switch.card * (∑ y ∈ cell, second y) + missed.card * (cell.card * penalty)
  calc
    _ ≤ ∑ y ∈ cell, ((Fintype.card P - switch.card) * first y + switch.card * second y +
        missed.card * penalty) := sum_le_sum pointwise
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const]
      simp only [nsmul_eq_mul, Nat.cast_id]
      ring

/-- Each cell of a partition may choose its own two offers. Only the
two score sums on the cell and its palette counts enter the bound. -/
theorem sum_cost_le_two_offer_partition {P Y I : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq Y]
    (cost : Y → P → Nat) (domain : Finset Y)
    (indices : Finset I) (cell : I → Finset Y)
    (badFirst badSecond : I → Finset P) (first second : I → Y → Nat) (penalty : Nat)
    (covers : indices.biUnion cell = domain)
    (disjoint : (↑indices : Set I).PairwiseDisjoint cell)
    (first_valid : ∀ i ∈ indices, ∀ y ∈ cell i, ∀ p ∉ badFirst i, cost y p ≤ first i y)
    (second_valid : ∀ i ∈ indices, ∀ y ∈ cell i, ∀ p ∉ badSecond i, cost y p ≤ second i y)
    (fallback_valid : ∀ i ∈ indices, ∀ y ∈ cell i, ∀ p ∈ badFirst i ∩ badSecond i,
      cost y p ≤ first i y + penalty) :
    (∑ y ∈ domain, ∑ p : P, cost y p) ≤
      ∑ i ∈ indices,
        ((Fintype.card P - (badFirst i \ badSecond i).card) * (∑ y ∈ cell i, first i y) +
          (badFirst i \ badSecond i).card * (∑ y ∈ cell i, second i y) +
          (badFirst i ∩ badSecond i).card * ((cell i).card * penalty)) := by
  rw [← covers, sum_biUnion disjoint]
  exact sum_le_sum fun i hi => sum_cost_le_two_offer_cell cost (cell i)
    (badFirst i) (badSecond i) (first i) (second i) penalty
    (first_valid i hi) (second_valid i hi) (fallback_valid i hi)

/-- Transport the multiplicities into the common scoring coordinates before
taking a weighted sum. The score table is used only in the final dot product. -/
theorem sum_transported_scores_eq_histogram {I Y : Type*} [Fintype I] [Fintype Y]
    (transport : I → Equiv.Perm Y) (weight : I → Y → Nat) (score : Y → Nat) :
    (∑ i : I, ∑ y : Y, weight i y * score (transport i y)) =
      ∑ y : Y, (∑ i : I, weight i ((transport i).symm y)) * score y := by
  calc
    _ = ∑ i : I, ∑ y : Y, weight i ((transport i).symm y) * score y := by
      apply sum_congr rfl
      intro i _
      simpa only [Equiv.symm_apply_apply] using
        (Equiv.sum_comp (transport i) (fun y => weight i ((transport i).symm y) * score y))
    _ = _ := by
      rw [sum_comm]
      simp only [sum_mul]


private theorem sum_fin_prefix {n k : Nat} (bound : k ≤ n) (f : Nat → Nat) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0)]
  calc
    _ = ∑ i ∈ range k, if i < k then f i else 0 := by
      symm
      apply sum_subset (range_mono bound)
      intro i _ off
      exact ite_eq_right (fun h => off (mem_range.mpr h))
    _ = _ := sum_congr rfl fun i hi => by simp [mem_range.mp hi]

/-- For sorted candidate scores, an order statistic contributes to a pooled
moment according to its rank. Tied scores retain their separate indices. -/
theorem pooled_antitone_moment {n : Nat} (score : Fin n → Nat) (sorted : Antitone score)
    (thresholds : Finset Nat) (degree : Nat) :
    (∑ t ∈ thresholds, ((univ.filter fun i => t < score i).card.choose (degree + 1))) =
      ∑ i : Fin n, i.val.choose degree * (thresholds.filter fun t => t < score i).card := by
  have sumChoose (k : Nat) : (∑ i ∈ range k, i.choose degree) = k.choose (degree + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.add_comm]
  have pointwise (t : Nat) :
      (univ.filter fun i => t < score i).card.choose (degree + 1) =
        ∑ i : Fin n, if t < score i then i.val.choose degree else 0 := by
    let passing := (univ : Finset (Fin n)).filter fun i => t < score i
    have hit (i : Fin n) : i ∈ passing ↔ t < score i := by simp [passing]
    by_cases live : passing.Nonempty
    · let last := passing.max' live
      have yes := (hit last).mp (passing.max'_mem live)
      have cut (i : Fin n) : t < score i ↔ i.val < last.val + 1 := by
        constructor
        · intro h
          exact Nat.lt_succ_of_le (show i.val ≤ last.val from passing.le_max' i ((hit i).mpr h))
        · intro h
          exact yes.trans_le (sorted (show i ≤ last from Nat.le_of_lt_succ h))
      simp only [card_filter, cut]
      rw [sum_fin_prefix (Nat.succ_le_of_lt last.isLt) (fun _ => 1),
        sum_fin_prefix (Nat.succ_le_of_lt last.isLt) (fun i => i.choose degree)]
      rw [sum_const, card_range, nsmul_eq_mul, Nat.mul_one, sumChoose]
      rfl
    · have none (i : Fin n) : ¬ t < score i := fun h => live ⟨i, (hit i).mpr h⟩
      simp [none]
  simp only [pointwise]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [card_filter, mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> simp

/-- A change of coordinates in the tail masks removes any common input
permutation. The tail factor depends only on the selected routes' relative
permutations and their individual threshold tests. -/
theorem relative_failure_intersection {B I : Type*} [Fintype B]
    (tests : I → B → Bool) (routes : I → Equiv.Perm B)
    (q : Finset I) (anchor : Equiv.Perm B) :
    (univ.filter fun b : B => ∀ i ∈ q, tests i (routes i b) = true).card =
    (univ.filter fun b : B => ∀ i ∈ q, tests i (routes i (anchor.symm b)) = true).card := by
  classical
  apply card_bij (fun b _ => anchor b)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hb ⊢
    exact hb
  · intro b _ c _ h
    exact anchor.injective h
  · intro b hb
    refine ⟨anchor.symm b, ?_, anchor.apply_symm_apply b⟩
    simpa only [mem_filter, mem_univ, true_and] using hb

/-- Minimum of the selected costs with the cap as the default. -/
@[expose] def cappedMinimum {I : Type*} (cap : Nat) (q : Finset I) (cost : I → Nat) : Nat :=
  (insert cap (q.image cost)).min' (insert_nonempty _ _)

/-- Combine all thresholds before counting tail masks. For one proposal
subset the weighted intersection sum can be evaluated by a single lookup
per mask in the prefix sums of the coefficients. The empty subset uses
the cap as its minimum. -/
theorem sum_threshold_intersections_eq_prefix {B I : Type*} [Fintype B]
    (cap : Nat) (q : Finset I) (cost : B → I → Nat) (coefficient : Nat → ℤ) :
    (∑ t ∈ range cap, coefficient t *
      ((univ.filter fun b : B => ∀ i ∈ q, t < cost b i).card : ℤ)) =
    ∑ b : B, ∑ t ∈ range (cappedMinimum cap q (cost b)), coefficient t := by
  classical
  have h (b : B) (t : Nat) : t < cappedMinimum cap q (cost b) ↔
      t < cap ∧ ∀ i ∈ q, t < cost b i := by
    simp [cappedMinimum, or_imp, forall_and]
  simp_rw [card_filter]
  push_cast
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_range, h]

/-- Thresholds that use the same majorant can share one aggregate moment
for each order. The certificate need only record the pooled moments. -/
theorem pool_moments_by_majorant {T G : Type*} [DecidableEq G]
    (thresholds : Finset T) (tag : T → G) (orders : G → Finset Nat)
    (coefficient : G → Nat → ℤ) (moment : T → Nat → ℤ) :
    (∑ t ∈ thresholds, ∑ j ∈ orders (tag t), coefficient (tag t) j * moment t j) =
      ∑ g ∈ thresholds.image tag, ∑ j ∈ orders g, coefficient g j *
        (∑ t ∈ thresholds with tag t = g, moment t j) := by
  rw [← sum_fiberwise_of_maps_to (g := tag) (t := thresholds.image tag)
    (fun t ht => mem_image_of_mem tag ht)]
  apply sum_congr rfl
  intro g _
  calc
    _ = ∑ t ∈ thresholds with tag t = g, ∑ j ∈ orders g, coefficient g j * moment t j := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = _ := by
      rw [sum_comm]
      simp_rw [mul_sum]

/-- Coefficients use the binomial basis. The recorded moments can be checked
separately from this row's polynomial and contribution to the budget. -/
structure MomentRow where
  available : Nat
  coefficients : List ℤ
  moments : List Nat

@[expose] def MomentRow.evaluate (r : MomentRow) (failures : Nat) : ℤ :=
  ((List.range r.coefficients.length).map
    (fun j => r.coefficients[j]?.getD 0 * (failures.choose j : ℤ))).sum

@[expose] def MomentRow.valid (r : MomentRow) (scale : Nat) : Bool :=
  (List.range (r.available + 1)).all fun n =>
    decide ((if n = r.available then (scale : ℤ) else 0) ≤ r.evaluate n)

@[expose] def MomentRow.contribution (r : MomentRow) : ℤ :=
  ((List.range r.coefficients.length).map
    (fun j => r.coefficients[j]?.getD 0 * ((r.moments[j]?.getD 0 : Nat) : ℤ))).sum

theorem MomentRow.evaluate_eq_sum (r : MomentRow) (failures : Nat) :
    r.evaluate failures =
      ∑ j ∈ range r.coefficients.length, r.coefficients[j]?.getD 0 * (failures.choose j : ℤ) := by
  rw [MomentRow.evaluate, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem MomentRow.contribution_eq_sum (r : MomentRow) :
    r.contribution =
      ∑ j ∈ range r.coefficients.length,
        r.coefficients[j]?.getD 0 * ((r.moments[j]?.getD 0 : Nat) : ℤ) := by
  rw [MomentRow.contribution, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem MomentRow.valid_sound (r : MomentRow) (scale : Nat) (h : r.valid scale = true)
    {n : Nat} (hn : n ≤ r.available) :
    (if n = r.available then (scale : ℤ) else 0) ≤ r.evaluate n :=
  of_decide_eq_true (List.all_eq_true.mp h n (List.mem_range.mpr (Nat.lt_succ_of_le hn)))

private theorem binEntropy_le_tangent {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    Real.binEntropy p ≤ Real.binEntropy q + (Real.log (1 - q) - Real.log q) * (p - q) := by
  have hq' : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hd := Real.hasDerivAt_binEntropy (ne_of_gt hq.1) (ne_of_lt hq.2)
  have hc := Real.strictConcave_binEntropy.concaveOn
  rcases lt_trichotomy p q with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt hp hq' h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hq' hp h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith

/-- At a fixed vector of trial probabilities, one bound on the weighted
sum of rate changes gives a bound on total binary entropy. -/
theorem sum_binEntropy_le_of_weighted_rates (rate trial : I → ℝ) (budget : ℝ)
    (hr : ∀ i, rate i ∈ Set.Icc 0 1) (ht : ∀ i, trial i ∈ Set.Ioo 0 1)
    (h : (∑ i : I, (Real.log (1 - trial i) - Real.log (trial i)) * (rate i - trial i)) ≤ budget) :
    (∑ i : I, Real.binEntropy (rate i)) ≤ (∑ i : I, Real.binEntropy (trial i)) + budget := by
  calc
    _ ≤ ∑ i : I, (Real.binEntropy (trial i) +
        (Real.log (1 - trial i) - Real.log (trial i)) * (rate i - trial i)) :=
      sum_le_sum fun i _ => binEntropy_le_tangent (hr i) (ht i)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl h

end Rubik.Cube.Slotnet61.Lookahead
