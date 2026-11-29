module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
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

end Rubik.SparseRowPatterns
