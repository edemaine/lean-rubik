module

public import Rubik.FlatTernaryBudget
public import Rubik.FlatTernaryTailChoice
import all Rubik.FlatTernaryBudget
import Mathlib.Tactic

/-! Deterministic row preparation using integer scores with a common
denominator. Each strip is handled independently. -/

@[expose] public section

namespace Rubik.Flat.Ternary.RowSelection

open Finset TailChoice
open Conjugated (parity)

def yes (k : Fin 3) : ℕ := if k = 0 then 2 else 4

def test {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i : Fin m)
    (a : Fin 12) (event : Fin m × Fin 3) : Bool :=
  decide ((allowed (parity (i.val / wide u)) (parity (i.val / dense u))
      (Sparse.sample a (q i event.1))).card = sizeAt event.2)

private theorem test_rate {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (h : ∀ i j, valid (q i j) = true) (i : Fin m) (event : Fin m × Fin 3) :
    (univ.filter fun a => test q u i a event).card = yes event.2 := by
  obtain ⟨j, k⟩ := event
  have rates := size_rates (parity (i.val / wide u)) (parity (i.val / dense u)) (q i j) (h i j)
  fin_cases k <;> norm_num [test, sizeAt, yes, rates.1, rates.2.1, rates.2.2]

def select {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (rows : List (Fin m)) :
    List (Fin 12) × (Fin m × Fin 3 → ℕ) :=
  prepare (yes ·.2) (cap ·.2 u) (rows.map (test q u)) (fun _ => 0)

private theorem term_bound {u r : ℕ} (hr : r ≤ wide u) (k : Fin 3) :
    (ways (yes k) (cap k u) r 0 : ℝ) ≤ (12 : ℝ) ^ r * decay ^ u := by
  have hy : yes k ≤ 12 := by unfold yes; split <;> decide
  have ht : 1 ≤ tilt k := by unfold tilt; split <;> norm_num
  have he : (12 : ℝ) - yes k + yes k * tilt k = 12 * (1 + (tilt k - 1) * chance k) := by
    by_cases hh : k = 0 <;> simp [yes, chance, hh] <;> ring
  have hb := ways_moment_bound (cap := cap k u) hy (tilt k) ht r 0
  rw [pow_zero, one_mul, he, mul_pow, mul_div_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (tail_bound hr k) (by positivity))

/-- The counters of the selected row preparations are exactly the counts
of the three exceptional request sizes. The total number of columns over
a cap is bounded by the sum of these three counts of exceptions. -/
theorem select_spec {m u : ℕ} (q : Board (Fin m) (Fin m)) (rows : List (Fin m))
    (h : ∀ i j, valid (q i j) = true) (hr : rows.length ≤ wide u) :
    let result := select q u rows
    result.1.length = rows.length ∧
    (∀ e, result.2 e = (((rows.map (test q u)).zip result.1).filter fun p => p.1 p.2 e).length) ∧
    ((univ.filter fun e : Fin m × Fin 3 => cap e.2 u < result.2 e).card : ℝ) ≤
      3 * m * decay ^ u := by
  have rates (row : Alphabet → Fin m × Fin 3 → Bool) (hh : row ∈ rows.map (test q u)) :
      ∀ e, (univ.filter fun a => row a e).card = yes e.2 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
    exact test_rate q u h i
  have hs := prepare_spec (yes ·.2) (cap ·.2 u) (rows.map (test q u)) rates (fun _ => 0)
  change (select q u rows).1.length = (rows.map (test q u)).length ∧ _ ∧ _ at hs
  simp only [List.length_map, zero_add] at hs
  refine ⟨hs.1, hs.2.1, ?_⟩
  let R := 12 ^ rows.length
  have hi : (potential (yes ·.2) (cap ·.2 u) rows.length
      (fun _ : Fin m × Fin 3 => 0) : ℝ) ≤ R * (3 * m * decay ^ u) := by
    unfold potential
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Fin m × Fin 3, (12 : ℝ) ^ rows.length * decay ^ u :=
        sum_le_sum fun e _ => term_bound hr e.2
      _ = _ := by simp [R, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]; ring
  have hp : (0 : ℝ) < R := by unfold R; positivity
  have hu : ((potential (yes ·.2) (cap ·.2 u) 0 (select q u rows).2 : ℕ) : ℝ) *
      R ≤ (potential (yes ·.2) (cap ·.2 u) rows.length (fun _ : Fin m × Fin 3 => 0) : ℝ) := by
    unfold R
    exact_mod_cast hs.2.2
  have he : potential (yes ·.2) (cap ·.2 u) 0 (select q u rows).2 =
      (univ.filter fun e : Fin m × Fin 3 => cap e.2 u < (select q u rows).2 e).card := by
    rw [potential, card_filter]
    rfl
  rw [← he]
  rw [mul_comm (R : ℝ) (3 * (m : ℝ) * decay ^ u)] at hi
  exact le_of_mul_le_mul_right (hu.trans hi) hp

end Rubik.Flat.Ternary.RowSelection
