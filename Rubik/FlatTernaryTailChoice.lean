module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.MinMax
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Choose row preparations by conditional expectation. The score table
counts the completions of a partially specified sequence of row choices. -/

@[expose] public section

namespace Rubik.Flat.Ternary.TailChoice

open Finset

abbrev Alphabet := Fin 12

/-- Of twelve choices, `yes` increase the counter. Count completions
finishing strictly above the cap, given the counter so far. -/
def ways (yes cap : ℕ) : ℕ → ℕ → ℕ
  | 0, c => if cap < c then 1 else 0
  | t + 1, c => (12 - yes) * ways yes cap t c + yes * ways yes cap t (c + 1)

theorem ways_le {yes cap : ℕ} (hy : yes ≤ 12) (t c : ℕ) : ways yes cap t c ≤ 12 ^ t := by
  induction t generalizing c with
  | zero => simp only [ways, pow_zero]; split <;> omega
  | succ t ih =>
    calc
      _ ≤ (12 - yes) * 12 ^ t + yes * 12 ^ t :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih c)) (Nat.mul_le_mul_left _ (ih (c + 1)))
      _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel hy, pow_succ, Nat.mul_comm]

theorem ways_moment_bound {yes cap : ℕ} (hy : yes ≤ 12) (θ : ℝ) (hθ : 1 ≤ θ)
    (t c : ℕ) :
    (ways yes cap t c : ℝ) ≤ θ ^ c * (12 - yes + yes * θ) ^ t / θ ^ cap := by
  have hp : 0 < θ := by linarith
  have hy' : (yes : ℝ) ≤ 12 := by exact_mod_cast hy
  let base : ℝ := 12 - yes + yes * θ
  induction t generalizing c with
  | zero =>
    simp only [ways, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, pow_zero, mul_one]
    split
    · apply (le_div_iff₀ (pow_pos hp _)).mpr
      rw [one_mul]
      exact pow_le_pow_right₀ hθ (by omega)
    · positivity
  | succ t ih =>
    change (ways yes cap (t + 1) c : ℝ) ≤ θ ^ c * base ^ (t + 1) / θ ^ cap
    rw [ways, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hy]
    push_cast
    calc
      _ ≤ (12 - (yes : ℝ)) * (θ ^ c * base ^ t / θ ^ cap) +
          (yes : ℝ) * (θ ^ (c + 1) * base ^ t / θ ^ cap) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih c) (sub_nonneg.mpr hy'))
          (mul_le_mul_of_nonneg_left (ih (c + 1)) (by positivity))
      _ = _ := by rw [pow_succ base, pow_succ θ c]; unfold base; ring

/-- The integer score is scaled by the common number `12 ^ t` of
possible independent choices of the remaining rows. -/
def potential {E : Type*} [Fintype E] (yes cap : E → ℕ) (t : ℕ) (c : E → ℕ) : ℕ :=
  ∑ e, ways (yes e) (cap e) t (c e)

def advance {E : Type*} (row : Alphabet → E → Bool) (c : E → ℕ) (a : Alphabet) (e : E) : ℕ :=
  c e + if row a e then 1 else 0

theorem potential_sum {E : Type*} [Fintype E] (yes cap : E → ℕ) (t : ℕ) (c : E → ℕ)
    (row : Alphabet → E → Bool)
    (hr : ∀ e, (univ.filter fun a => row a e).card = yes e) :
    (∑ a, potential yes cap t (advance row c a)) = potential yes cap (t + 1) c := by
  unfold potential
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have heta (a : Alphabet) : ways (yes e) (cap e) t (advance row c a e) =
      if row a e then ways (yes e) (cap e) t (c e + 1) else ways (yes e) (cap e) t (c e) := by
    cases h : row a e <;> simp [advance, h]
  have hn : ((univ : Finset Alphabet).filter fun a => ¬row a e = true).card = 12 - yes e := by
    have hh := card_filter_add_card_filter_not (s := (univ : Finset Alphabet)) (fun a => row a e = true)
    rw [hr e, card_univ, Fintype.card_fin] at hh
    omega
  simp_rw [heta]
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul, hr e, hn, Nat.cast_id, ways]
  ac_rfl

def best {E : Type*} [Fintype E] (yes cap : E → ℕ) (t : ℕ) (c : E → ℕ)
    (row : Alphabet → E → Bool) : Alphabet :=
  ((List.finRange 12).argmin fun a => potential yes cap t (advance row c a)).getD 0

private theorem best_le {E : Type*} [Fintype E] (yes cap : E → ℕ) (t : ℕ) (c : E → ℕ)
    (row : Alphabet → E → Bool) (a : Alphabet) :
    potential yes cap t (advance row c (best yes cap t c row)) ≤ potential yes cap t (advance row c a) := by
  let score (a : Alphabet) := potential yes cap t (advance row c a)
  change score (((List.finRange 12).argmin score).getD 0) ≤ score a
  cases hh : (List.finRange 12).argmin score with
  | none => exact (by simpa using List.argmin_eq_none.mp hh : False).elim
  | some x => exact List.le_of_mem_argmin (List.mem_finRange a) (by simp [hh])

theorem best_preserves_potential {E : Type*} [Fintype E] (yes cap : E → ℕ) (t : ℕ) (c : E → ℕ)
    (row : Alphabet → E → Bool)
    (hr : ∀ e, (univ.filter fun a => row a e).card = yes e) :
    12 * potential yes cap t (advance row c (best yes cap t c row)) ≤ potential yes cap (t + 1) c := by
  have hh := Finset.sum_le_sum (s := (univ : Finset Alphabet))
    (fun a _ => best_le yes cap t c row a)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, potential_sum yes cap t c row hr] at hh
  simpa only [Nat.cast_id] using hh

/-- Record each minimizer together with the final counters. All candidate
comparisons use the same table indexed by the remaining length and a counter. -/
def prepare {E : Type*} [Fintype E] (yes cap : E → ℕ) :
    List (Alphabet → E → Bool) → (E → ℕ) → List Alphabet × (E → ℕ)
  | [], c => ([], c)
  | row :: rows, c =>
    let a := best yes cap rows.length c row
    let r := prepare yes cap rows (advance row c a)
    (a :: r.1, r.2)

theorem prepare_spec {E : Type*} [Fintype E] (yes cap : E → ℕ)
    (rows : List (Alphabet → E → Bool))
    (hr : ∀ row ∈ rows, ∀ e, (univ.filter fun a => row a e).card = yes e) (c : E → ℕ) :
    let r := prepare yes cap rows c
    r.1.length = rows.length ∧
    (∀ e, r.2 e = c e + ((rows.zip r.1).filter fun p => p.1 p.2 e).length) ∧
    potential yes cap 0 r.2 * 12 ^ rows.length ≤ potential yes cap rows.length c := by
  induction rows generalizing c with
  | nil => simp [prepare]
  | cons row rows ih =>
    let a := best yes cap rows.length c row
    let c' := advance row c a
    let r := prepare yes cap rows c'
    have hh := ih (fun p hp => hr p (List.mem_cons_of_mem _ hp)) c'
    refine ⟨by simpa [prepare, a, c'] using hh.1, ?_, ?_⟩
    · intro e
      change r.2 e = c e + (((row, a) :: rows.zip r.1).filter fun p => p.1 p.2 e).length
      rw [hh.2.1]
      by_cases h : row a e = true <;> simp [r, c', advance, h, Nat.add_assoc, Nat.add_comm]
    · change potential yes cap 0 r.2 * 12 ^ (rows.length + 1) ≤ potential yes cap (rows.length + 1) c
      calc
        _ = (potential yes cap 0 r.2 * 12 ^ rows.length) * 12 := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ potential yes cap rows.length c' * 12 := Nat.mul_le_mul_right _ hh.2.2
        _ ≤ _ := by
          simpa only [Nat.mul_comm] using
            best_preserves_potential yes cap rows.length c row (hr row (by simp))

end Rubik.Flat.Ternary.TailChoice
