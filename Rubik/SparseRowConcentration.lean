module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

/-! Count the settings that exceed a weight limit when the rows are sampled
independently from a finite set. -/

@[expose] public section

namespace Rubik.SparseRowPatterns

open Finset

variable {A : Type*} [Fintype A]

def rowWeight {w : ℕ} (test : Fin w → A → Bool) (pick : Fin w → A) : ℕ :=
  (univ.filter fun i => test i (pick i)).card

def heavy {w : ℕ} (test : Fin w → A → Bool) (k : ℕ) : Finset (Fin w → A) :=
  univ.filter fun pick => k < rowWeight test pick

omit [Fintype A] in
private theorem weight_pow_eq_prod {w : ℕ} (test : Fin w → A → Bool)
    (pick : Fin w → A) (θ : ℝ) :
    θ ^ rowWeight test pick = ∏ i, if test i (pick i) then θ else 1 := by
  rw [Finset.prod_ite]
  simp [rowWeight]

private theorem row_sum {w : ℕ} (test : Fin w → A → Bool) (i : Fin w) (θ : ℝ) :
    (∑ a, if test i a then θ else 1) =
      Fintype.card A + (θ - 1) * (univ.filter fun a => test i a).card := by
  have heq (a : A) : (if test i a then θ else 1) =
      1 + (if test i a then θ - 1 else 0) := by
    split <;> ring
  simp_rw [heq]
  rw [sum_add_distrib, sum_ite]
  simp [mul_comm]
  ring

/-- An exponential bound for the proportion of settings above the weight
limit, using just the one-row proportions. -/
theorem proportion_heavy_le {w : ℕ} (test : Fin w → A → Bool) (k : ℕ)
    (p θ : ℝ) (hθ : 1 ≤ θ) (hn : 0 < Fintype.card A)
    (hrows : ∀ i, ((univ.filter fun a => test i a).card : ℝ) ≤ p * Fintype.card A) :
    ((heavy test k).card : ℝ) / (Fintype.card A : ℝ) ^ w ≤
      (1 + (θ - 1) * p) ^ w / θ ^ k := by
  have hpos : 0 < θ := by linarith
  have hc : 0 < (Fintype.card A : ℝ) := by exact_mod_cast hn
  have hweighted :
      ((heavy test k).card : ℝ) * θ ^ k ≤
        ((Fintype.card A : ℝ) * (1 + (θ - 1) * p)) ^ w := by
    calc
      _ = ∑ pick ∈ heavy test k, θ ^ k := by simp [mul_comm]
      _ ≤ ∑ pick ∈ heavy test k, θ ^ rowWeight test pick := by
        apply sum_le_sum
        intro pick hpick
        apply pow_le_pow_right₀ hθ
        exact (mem_filter.mp hpick).2.le
      _ ≤ ∑ pick : Fin w → A, θ ^ rowWeight test pick := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = ∏ i, ∑ a, if test i a then θ else 1 := by
        rw [Fintype.prod_sum]
        apply sum_congr rfl
        intro pick _
        exact weight_pow_eq_prod test pick θ
      _ ≤ ∏ _ : Fin w, (Fintype.card A : ℝ) * (1 + (θ - 1) * p) := by
        apply prod_le_prod₀
        · intro i _
          apply sum_nonneg
          intro a _
          split <;> linarith
        · intro i _
          rw [row_sum]
          calc
            _ ≤ Fintype.card A + (θ - 1) * (p * Fintype.card A) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrows i) (sub_nonneg.mpr hθ))
            _ = _ := by ring
      _ = _ := by simp
  rw [mul_pow] at hweighted
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos hc _)).mpr (by simpa [mul_comm] using hweighted)

/-- The concentration bound survives conditioning on any other finite
set of choices when the one-row bounds hold for each condition. -/
theorem proportion_heavy_prod_le {B : Type*} [Fintype B] [Nonempty B] {w : ℕ}
    (test : B → Fin w → A → Bool) (k : ℕ) (p θ : ℝ) (hθ : 1 ≤ θ)
    (hn : 0 < Fintype.card A)
    (hrows : ∀ b i, ((univ.filter fun a => test b i a).card : ℝ) ≤ p * Fintype.card A) :
    ((univ.filter fun x : B × (Fin w → A) => k < rowWeight (test x.1) x.2).card : ℝ) /
        (Fintype.card (B × (Fin w → A)) : ℝ) ≤
      (1 + (θ - 1) * p) ^ w / θ ^ k := by
  let D : ℝ := (Fintype.card A : ℝ) ^ w
  let R : ℝ := (1 + (θ - 1) * p) ^ w / θ ^ k
  have hD : 0 < D := pow_pos (by exact_mod_cast hn) _
  have hB : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card B)
  have hcount :
      (univ.filter fun x : B × (Fin w → A) => k < rowWeight (test x.1) x.2).card =
        ∑ b, (heavy (test b) k).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    exact (Finset.card_filter (fun pick => k < rowWeight (test b) pick) univ).symm
  rw [hcount, Nat.cast_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  change (∑ b, ((heavy (test b) k).card : ℝ)) / ((Fintype.card B : ℝ) * D) ≤ R
  apply (div_le_iff₀ (mul_pos hB hD)).mpr
  calc
    _ ≤ ∑ _ : B, R * D := sum_le_sum fun b _ =>
      (div_le_iff₀ hD).mp (proportion_heavy_le (test b) k p θ hθ hn (hrows b))
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Restrict a finite product sample to disjoint row indices, while fixing
one additional index on which every row's test may depend. -/
theorem proportion_heavy_rows_le {J : Type*} [Fintype J] [DecidableEq J] [Nonempty A] {w : ℕ}
    (rows : Fin w ↪ J) (col : J) (hcol : col ∉ Set.range rows)
    (test : A → Fin w → A → Bool) (k : ℕ) (p θ : ℝ) (hθ : 1 ≤ θ)
    (hrows : ∀ b i, ((univ.filter fun a => test b i a).card : ℝ) ≤ p * Fintype.card A) :
    ((univ.filter fun x : J → A => k < rowWeight (test (x col)) (x ∘ rows)).card : ℝ) /
        (Fintype.card (J → A) : ℝ) ≤ (1 + (θ - 1) * p) ^ w / θ ^ k := by
  classical
  let B : Type _ := {i : J // i ∉ Set.range rows}
  let _ : Fintype B := Fintype.ofFinite _
  let col' : B := ⟨col, hcol⟩
  let fromSum : B ⊕ Fin w ≃ J :=
    (Equiv.sumCongr (Equiv.refl B) (Equiv.ofInjective rows rows.injective)).trans
      ((Equiv.sumComm B (Set.range rows)).trans (Equiv.Set.sumCompl (Set.range rows)))
  let split : (J → A) ≃ (B → A) × (Fin w → A) :=
    (Equiv.arrowCongr fromSum.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hleft (x : J → A) : (split x).1 col' = x col := by
    show x (fromSum (Sum.inl col')) = x col
    rfl
  have hright (x : J → A) : (split x).2 = x ∘ rows := by
    funext i
    show x (fromSum (Sum.inr i)) = x (rows i)
    rfl
  have hc := Fintype.card_congr split
  have hfilter :
      (univ.filter fun x : J → A => k < rowWeight (test (x col)) (x ∘ rows)).card =
      (univ.filter fun x : (B → A) × (Fin w → A) =>
        k < rowWeight (test (x.1 col')) x.2).card := by
    apply Finset.card_nbij split
    · intro x hx
      simpa only [mem_coe, mem_filter, mem_univ, true_and, hleft, hright] using hx
    · exact fun _ _ _ _ h => split.injective h
    · intro y hy
      refine ⟨split.symm y, ?_, split.apply_symm_apply y⟩
      rw [← split.apply_symm_apply y] at hy
      simpa only [mem_coe, mem_filter, mem_univ, true_and, hleft, hright] using hy
  rw [hfilter, hc]
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  exact proportion_heavy_prod_le (B := B → A) (fun b => test (b col')) k p θ hθ hpos
    (fun b i => hrows (b col') i)

/-- Independent choices restricted to an arbitrary subset of indices. -/
theorem proportion_heavy_restrict_le {J : Type*} [Fintype J] [DecidableEq J] [Nonempty A]
    {w : ℕ} (rows : Fin w ↪ J) (test : Fin w → A → Bool) (k : ℕ) (p θ : ℝ) (hθ : 1 ≤ θ)
    (hrows : ∀ i, ((univ.filter fun a => test i a).card : ℝ) ≤ p * Fintype.card A) :
    ((univ.filter fun x : J → A => k < rowWeight test (x ∘ rows)).card : ℝ) /
        (Fintype.card (J → A) : ℝ) ≤ (1 + (θ - 1) * p) ^ w / θ ^ k := by
  classical
  let B : Type _ := {i : J // i ∉ Set.range rows}
  let _ : Fintype B := Fintype.ofFinite _
  let fromSum : B ⊕ Fin w ≃ J :=
    (Equiv.sumCongr (Equiv.refl B) (Equiv.ofInjective rows rows.injective)).trans
      ((Equiv.sumComm B (Set.range rows)).trans (Equiv.Set.sumCompl (Set.range rows)))
  let split : (J → A) ≃ (B → A) × (Fin w → A) :=
    (Equiv.arrowCongr fromSum.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hright (x : J → A) : (split x).2 = x ∘ rows := by
    funext i
    show x (fromSum (Sum.inr i)) = x (rows i)
    rfl
  have hfilter :
      (univ.filter fun x : J → A => k < rowWeight test (x ∘ rows)).card =
      (univ.filter fun x : (B → A) × (Fin w → A) => k < rowWeight test x.2).card := by
    apply Finset.card_nbij split
    · intro x hx
      simpa only [mem_coe, mem_filter, mem_univ, true_and, hright] using hx
    · exact fun _ _ _ _ h => split.injective h
    · intro y hy
      refine ⟨split.symm y, ?_, split.apply_symm_apply y⟩
      rw [← split.apply_symm_apply y] at hy
      simpa only [mem_coe, mem_filter, mem_univ, true_and, hright] using hy
  rw [hfilter, Fintype.card_congr split]
  exact proportion_heavy_prod_le (B := B → A) (fun _ => test) k p θ hθ
    Fintype.card_pos (fun _ i => hrows i)

end Rubik.SparseRowPatterns
