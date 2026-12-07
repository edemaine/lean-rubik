module

public import Rubik.FlatTernaryActions
public import Rubik.BinaryMaskCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! Cover the first-pass requests by sampling the eleven weighted choices. -/

@[expose] public section

namespace Rubik.Flat.Ternary

open Finset
open Conjugated (parity)

def count {I : Type*} [Fintype I] (request : I → Finset (Fin 11)) (k : ℕ) : ℕ :=
  (univ.filter fun i => (request i).card = k).card

/-- Rounded-up negative base-two log of the match probability, scaled by 1000. -/
def weight (s : Finset (Fin 11)) : ℕ :=
  if s.card = 5 then 1138 else if s.card = 6 then 875 else if s.card = 8 then 460 else 0

set_option exponentiation.threshold 1000 in
private theorem weight_bound (s : Finset (Fin 11)) (h : s.card ∈ ({5, 6, 8, 11} : Finset ℕ)) :
    11 ^ 1000 ≤ s.card ^ 1000 * 2 ^ weight s := by
  have h₅ : 11 ^ 1000 ≤ 5 ^ 1000 * 2 ^ 1138 := by decide +kernel
  have h₆ : 11 ^ 1000 ≤ 6 ^ 1000 * 2 ^ 875 := by decide +kernel
  have h₈ : 11 ^ 1000 ≤ 8 ^ 1000 * 2 ^ 460 := by decide +kernel
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h | h
  · rw [show weight s = 1138 by simp [weight, h], h]
    exact h₅
  · rw [show weight s = 875 by simp [weight, h], h]
    exact h₆
  · rw [show weight s = 460 by simp [weight, h], h]
    exact h₈
  · simp only [weight, h, show (11 : ℕ) ≠ 5 by decide, show (11 : ℕ) ≠ 6 by decide,
      show (11 : ℕ) ≠ 8 by decide, ite_false, pow_zero, mul_one, le_refl]

def enough {I : Type*} [Fintype I] (u : ℕ) (request : I → Finset (Fin 11)) : Prop :=
  11 ^ Fintype.card I ≤ 2 ^ (997 * u) * ∏ i, (request i).card

instance {I : Type*} [Fintype I] (u : ℕ) (request : I → Finset (Fin 11)) :
    Decidable (enough u request) := inferInstanceAs (Decidable (_ ≤ _))

theorem weight_sum_le {I : Type*} [Fintype I] {u : ℕ} (request : I → Finset (Fin 11))
    (h₅ : count request 5 ≤ 262 * u) (h₆ : count request 6 ≤ 523 * u)
    (h₈ : count request 8 ≤ 523 * u) :
    (∑ i, weight (request i)) ≤ 997 * u * 1000 := by
  classical
  have he (i : I) : weight (request i) =
      (if (request i).card = 5 then 1138 else 0) +
      (if (request i).card = 6 then 875 else 0) +
      (if (request i).card = 8 then 460 else 0) := by
    by_cases h5 : (request i).card = 5 <;> by_cases h6 : (request i).card = 6 <;>
      by_cases h8 : (request i).card = 8 <;> simp_all [weight]
  simp_rw [he]
  simp only [sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero]
  change count request 5 * 1138 + count request 6 * 875 + count request 8 * 460 ≤ _
  omega


set_option exponentiation.threshold 1000 in
/-- The sum of rounded logarithmic costs bounds the reciprocal match fraction. -/
theorem match_bound {I : Type*} [Fintype I] (request : I → Finset (Fin 11)) (bits : ℕ)
    (h : ∀ i, (request i).card ∈ ({5, 6, 8, 11} : Finset ℕ))
    (hs : (∑ i, weight (request i)) ≤ bits * 1000) :
    11 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card := by
  classical
  let v : ℕ := ∏ i, (request i).card
  have hp : (11 ^ Fintype.card I : ℕ) ^ 1000 ≤ (2 ^ bits * v) ^ 1000 := by
    calc
      _ = ∏ _ : I, 11 ^ 1000 := by rw [prod_const, card_univ, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ∏ i, (request i).card ^ 1000 * 2 ^ weight (request i) :=
        prod_le_prod fun i _ => weight_bound (request i) (h i)
      _ = v ^ 1000 * 2 ^ (∑ i, weight (request i)) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
      _ ≤ v ^ 1000 * 2 ^ (bits * 1000) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm]
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 1000 ≠ 0)).mp hp

theorem enough_of_counts {I : Type*} [Fintype I] {u : ℕ} (request : I → Finset (Fin 11))
    (h : ∀ i, (request i).card ∈ ({5, 6, 8, 11} : Finset ℕ))
    (h₅ : count request 5 ≤ 262 * u) (h₆ : count request 6 ≤ 523 * u)
    (h₈ : count request 8 ≤ 523 * u) : enough u request :=
  match_bound request (997 * u) h (weight_sum_le request h₅ h₆ h₈)

set_option maxHeartbeats 800000 in
theorem exists_palette_for_bits (I : Type*) [Fintype I] (bits : ℕ) :
    ∃ masks : Finset (I → Fin 11), masks.card ≤ 2 ^ bits * (11 * Fintype.card I + 1) ∧
      ∀ request : I → Finset (Fin 11), (11 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card) → ∃ a ∈ masks, ∀ i, a i ∈ request i := by
  classical
  let requests := (univ : Finset (I → Finset (Fin 11))).filter fun request => 11 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card
  have hc : requests.card ≤ 2 ^ (11 * Fintype.card I) := by
    calc
      _ ≤ (univ : Finset (I → Finset (Fin 11))).card := card_filter_le _ _
      _ = _ := by simp [Fintype.card_finset, pow_mul]
  have hm (request : I → Finset (Fin 11)) (hr : request ∈ requests) :
      (univ : Finset (I → Fin 11)).card ≤ 2 ^ bits *
        (univ.filter fun a : I → Fin 11 => ∀ i, a i ∈ request i).card := by
    have he : (univ.filter fun a : I → Fin 11 => ∀ i, a i ∈ request i) = Fintype.piFinset request := by
      ext a
      simp [Fintype.mem_piFinset]
    rw [he, Fintype.card_piFinset, card_univ, Fintype.card_fun, Fintype.card_fin]
    exact (mem_filter.mp hr).2
  obtain ⟨masks, _, hsize, hcover⟩ :=
    BinaryMaskCover.exists_finite_cover (univ : Finset (I → Fin 11)) univ_nonempty
      requests (fun (a : I → Fin 11) r => ∀ i, a i ∈ r i)
      (M := 2 ^ bits) (by positivity) hc hm
  exact ⟨masks, hsize, fun request hr => hcover request (mem_filter.mpr ⟨mem_univ _, hr⟩)⟩

theorem exists_palette (I : Type*) [Fintype I] (u : ℕ) :
    ∃ masks : Finset (I → Fin 11), masks.card ≤ 2 ^ (997 * u) * (11 * Fintype.card I + 1) ∧
      ∀ request, enough u request → ∃ a ∈ masks, ∀ i, a i ∈ request i :=
  exists_palette_for_bits I (997 * u)

noncomputable def palette {m : ℕ} (rows : Finset (Fin m)) (u : ℕ) : Finset (rows → Fin 11) :=
  (exists_palette rows u).choose

theorem palette_spec {m : ℕ} (rows : Finset (Fin m)) (u : ℕ) :
    (palette rows u).card ≤ 2 ^ (997 * u) * (11 * rows.card + 1) ∧
      ∀ request, enough u request → ∃ a ∈ palette rows u, ∀ i, a i ∈ request i := by
  simpa only [palette, Fintype.card_coe] using (exists_palette rows u).choose_spec

def request {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (rows : Finset (Fin m)) (j : Fin m) :
    rows → Finset (Fin 11) :=
  fun i => allowed (parity (i.val.val / wide u)) (parity (i.val.val / dense u)) (q i.val j)

noncomputable def answer {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (rows : Finset (Fin m)) (j : Fin m) : rows → Fin 11 :=
  if h : enough u (request q u rows j) then ((palette_spec rows u).2 _ h).choose
  else fun i => ((request q u rows j i).toList.head?).getD 0

theorem answer_mem_palette {m : ℕ} {q : Board (Fin m) (Fin m)} {u : ℕ}
    {rows : Finset (Fin m)} {j : Fin m} (h : enough u (request q u rows j)) :
    answer q u rows j ∈ palette rows u := by
  simp only [answer, dite_eq_left h]
  exact ((palette_spec rows u).2 _ h).choose_spec.1

theorem answer_mem_request {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (rows : Finset (Fin m)) (j : Fin m) (i : rows) (hv : valid (q i.val j) = true) :
    answer q u rows j i ∈ request q u rows j i := by
  by_cases h : enough u (request q u rows j)
  · simp only [answer, dite_eq_left h]
    exact ((palette_spec rows u).2 _ h).choose_spec.2 i
  · have hn : (request q u rows j i).Nonempty := by
      rw [← card_pos]
      have hs := allowed_sizes (parity (i.val.val / wide u)) (parity (i.val.val / dense u)) _ hv
      simp only [mem_insert, mem_singleton] at hs
      change 0 < (allowed _ _ _).card
      omega
    simp only [answer, dite_eq_right h]
    cases hlist : (request q u rows j i).toList with
    | nil => exact (hn.ne_empty (by simpa using hlist)).elim
    | cons a l =>
      have hm : a ∈ (request q u rows j i).toList := by simp [hlist]
      simpa only [hlist, List.head?_cons, Option.getD_some] using mem_toList.mp hm

end Rubik.Flat.Ternary
