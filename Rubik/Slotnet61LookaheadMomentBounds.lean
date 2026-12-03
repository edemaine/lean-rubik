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
