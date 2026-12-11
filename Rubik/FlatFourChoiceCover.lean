module

public import Rubik.FlatFourChoiceActions
public import Rubik.BinaryMaskCover
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! Cover the first-pass requests by sampling the sixteen weighted choices. -/

@[expose] public section

namespace Rubik.Flat.FourChoice

open Finset
open Conjugated (parity)

def count {I : Type*} [Fintype I] (request : I → Finset (Fin 16)) (k : Fin 3) : ℕ :=
  (univ.filter fun i => counted k (request i).card).card

/-- Rounded-up negative base-two log of the match probability, scaled by 10000. -/
def weight (s : Finset (Fin 16)) : ℕ :=
  if s.card = 7 then 11927 else if s.card = 9 then 8301 else if s.card = 13 then 2996 else 0

set_option maxRecDepth 32768 in
private theorem weight_bound (s : Finset (Fin 16)) (h : s.card ∈ ({7, 9, 13, 16} : Finset ℕ)) :
    16 ^ 10000 ≤ s.card ^ 10000 * 2 ^ weight s := by
  have hSmall : 16 ^ 10000 ≤ 7 ^ 10000 * 2 ^ 11927 := by decide +kernel
  have hMedium : 16 ^ 10000 ≤ 9 ^ 10000 * 2 ^ 8301 := by decide +kernel
  have h₁₃ : 16 ^ 10000 ≤ 13 ^ 10000 * 2 ^ 2996 := by decide +kernel
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h | h
  · rw [show weight s = 11927 by simp [weight, h], h]
    exact hSmall
  · rw [show weight s = 8301 by simp [weight, h], h]
    exact hMedium
  · rw [show weight s = 2996 by simp [weight, h], h]
    exact h₁₃
  · rw [show weight s = 0 by simp [weight, h], h, pow_zero, mul_one]

def enough {I : Type*} [Fintype I] (u : ℕ) (request : I → Finset (Fin 16)) : Prop :=
  16 ^ Fintype.card I ≤ 2 ^ (99966 * u) * ∏ i, (request i).card

instance {I : Type*} [Fintype I] (u : ℕ) (request : I → Finset (Fin 16)) :
    Decidable (enough u request) := inferInstanceAs (Decidable (_ ≤ _))

/-- Charge every row the cost of the largest request mass, then charge
the surcharge for mass at most nine and a second surcharge for mass seven. -/
theorem weight_sum_le {I : Type*} [Fintype I] {u : ℕ} (request : I → Finset (Fin 16))
    (hs : ∀ i, (request i).card ∈ ({7, 9, 13} : Finset ℕ))
    (hr : Fintype.card I ≤ wide u)
    (hSmall : count request 0 ≤ 26646 * u) (hMedium : count request 1 ≤ 79936 * u) :
    (∑ i, weight (request i)) ≤ 99966 * u * 10000 := by
  classical
  have he (i : I) : weight (request i) = 2996 +
      (if counted 0 (request i).card then 3626 else 0) +
      (if counted 1 (request i).card then 5305 else 0) := by
    have h := hs i
    simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h <;> simp [weight, counted, h]
  simp_rw [he]
  simp only [sum_add_distrib, sum_ite, sum_const, nsmul_eq_mul, mul_zero,
    add_zero, card_univ]
  change Fintype.card I * 2996 + count request 0 * 3626 + count request 1 * 5305 ≤ _
  unfold wide at hr
  omega

set_option exponentiation.threshold 10000 in
/-- The sum of rounded logarithmic costs bounds the reciprocal match fraction. -/
theorem match_bound {I : Type*} [Fintype I] (request : I → Finset (Fin 16)) (bits : ℕ)
    (h : ∀ i, (request i).card ∈ ({7, 9, 13, 16} : Finset ℕ))
    (hs : (∑ i, weight (request i)) ≤ bits * 10000) :
    16 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card := by
  classical
  let v : ℕ := ∏ i, (request i).card
  have hp : (16 ^ Fintype.card I : ℕ) ^ 10000 ≤ (2 ^ bits * v) ^ 10000 := by
    calc
      _ = ∏ _ : I, 16 ^ 10000 := by rw [prod_const, card_univ, ← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ∏ i, (request i).card ^ 10000 * 2 ^ weight (request i) :=
        prod_le_prod fun i _ => weight_bound (request i) (h i)
      _ = v ^ 10000 * 2 ^ (∑ i, weight (request i)) := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
      _ ≤ v ^ 10000 * 2 ^ (bits * 10000) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm]
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10000 ≠ 0)).mp hp

theorem enough_of_counts {I : Type*} [Fintype I] {u : ℕ} (request : I → Finset (Fin 16))
    (h : ∀ i, (request i).card ∈ ({7, 9, 13} : Finset ℕ))
    (hr : Fintype.card I ≤ wide u)
    (hSmall : count request 0 ≤ 26646 * u) (hMedium : count request 1 ≤ 79936 * u) : enough u request :=
  match_bound request (99966 * u)
    (fun i => by simpa only [mem_insert, mem_singleton] using
      (show (request i).card = 7 ∨ (request i).card = 9 ∨
          (request i).card = 13 ∨ (request i).card = 16 from by
        have hi := h i
        simp only [mem_insert, mem_singleton] at hi
        tauto))
    (weight_sum_le request h hr hSmall hMedium)

set_option maxHeartbeats 800000 in
theorem exists_palette_for_bits (I : Type*) [Fintype I] (bits : ℕ) :
    ∃ masks : Finset (I → Fin 16), masks.card ≤ 2 ^ bits * (16 * Fintype.card I + 1) ∧
      ∀ request : I → Finset (Fin 16), (16 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card) → ∃ a ∈ masks, ∀ i, a i ∈ request i := by
  classical
  let requests := (univ : Finset (I → Finset (Fin 16))).filter fun request => 16 ^ Fintype.card I ≤ 2 ^ bits * ∏ i, (request i).card
  have hc : requests.card ≤ 2 ^ (16 * Fintype.card I) := by
    calc
      _ ≤ (univ : Finset (I → Finset (Fin 16))).card := card_filter_le _ _
      _ = _ := by simp [Fintype.card_finset, pow_mul]
  have hm (request : I → Finset (Fin 16)) (hr : request ∈ requests) :
      (univ : Finset (I → Fin 16)).card ≤ 2 ^ bits *
        (univ.filter fun a : I → Fin 16 => ∀ i, a i ∈ request i).card := by
    have he : (univ.filter fun a : I → Fin 16 => ∀ i, a i ∈ request i) = Fintype.piFinset request := by
      ext a
      simp [Fintype.mem_piFinset]
    rw [he, Fintype.card_piFinset, card_univ, Fintype.card_fun, Fintype.card_fin]
    exact (mem_filter.mp hr).2
  obtain ⟨masks, _, hsize, hcover⟩ :=
    BinaryMaskCover.exists_finite_cover (univ : Finset (I → Fin 16)) univ_nonempty
      requests (fun (a : I → Fin 16) r => ∀ i, a i ∈ r i)
      (M := 2 ^ bits) (by positivity) hc hm
  exact ⟨masks, hsize, fun request hr => hcover request (mem_filter.mpr ⟨mem_univ _, hr⟩)⟩

theorem exists_palette (I : Type*) [Fintype I] (u : ℕ) :
    ∃ masks : Finset (I → Fin 16), masks.card ≤ 2 ^ (99966 * u) * (16 * Fintype.card I + 1) ∧
      ∀ request, enough u request → ∃ a ∈ masks, ∀ i, a i ∈ request i :=
  exists_palette_for_bits I (99966 * u)

noncomputable def palette {m : ℕ} (rows : Finset (Fin m)) (u : ℕ) : Finset (rows → Fin 16) :=
  (exists_palette rows u).choose

theorem palette_spec {m : ℕ} (rows : Finset (Fin m)) (u : ℕ) :
    (palette rows u).card ≤ 2 ^ (99966 * u) * (16 * rows.card + 1) ∧
      ∀ request, enough u request → ∃ a ∈ palette rows u, ∀ i, a i ∈ request i := by
  simpa only [palette, Fintype.card_coe] using (exists_palette rows u).choose_spec

def request {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (rows : Finset (Fin m)) (j : Fin m) :
    rows → Finset (Fin 16) :=
  fun i => allowed (parity (i.val.val / wide u)) (parity (i.val.val / dense u)) (q i.val j)

noncomputable def answer {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (rows : Finset (Fin m)) (j : Fin m) : rows → Fin 16 :=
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

end Rubik.Flat.FourChoice
