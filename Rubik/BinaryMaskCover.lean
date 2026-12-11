module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A small family of binary masks can realize every assignment on a
bounded number of specified coordinates. -/

@[expose] public section

namespace Rubik.BinaryMaskCover

open Finset

private theorem cover_step {A E : Type*} (s : Finset A) (hs : s.Nonempty) (r : Finset E)
    (hit : A → E → Prop) [∀ a b, Decidable (hit a b)] {M : ℕ} (hM : 0 < M)
    (h : ∀ b ∈ r, s.card ≤ M * (s.filter fun a => hit a b).card) :
    ∃ a ∈ s, ((r.filter fun b => ¬hit a b).card : ℝ) ≤ (1 - 1 / M) * r.card := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have bound (b : E) (hb : b ∈ r) :
      ((s.filter fun a => ¬hit a b).card : ℝ) ≤ (1 - 1 / M) * s.card := by
    have h₁ : (s.card : ℝ) ≤ M * ((s.filter fun a => hit a b).card : ℝ) := by
      exact_mod_cast h b hb
    have h₂ : ((s.filter fun a => hit a b).card : ℝ) + (s.filter fun a => ¬hit a b).card = s.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := s) (fun a => hit a b)
    have h₃ : (s.card : ℝ) / M ≤ (s.filter fun a => hit a b).card := by
      apply (div_le_iff₀ hm).mpr
      simpa only [mul_comm] using h₁
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  apply exists_le_of_sum_le hs
  calc
    _ = ∑ b ∈ r, ((s.filter fun a => ¬hit a b).card : ℝ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_comm
    _ ≤ ∑ _b ∈ r, (1 - 1 / (M : ℝ)) * s.card := sum_le_sum bound
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

private theorem cover_steps {A E : Type*} (s : Finset A) (hs : s.Nonempty) (r : Finset E)
    (hit : A → E → Prop) [∀ a b, Decidable (hit a b)] {M : ℕ} (hM : 0 < M)
    (h : ∀ b ∈ r, s.card ≤ M * (s.filter fun a => hit a b).card) (n : ℕ) :
    ∃ l : List A, l.length = n ∧ (∀ a ∈ l, a ∈ s) ∧
      ((r.filter fun b => ∀ a ∈ l, ¬hit a b).card : ℝ) ≤ (1 - 1 / M) ^ n * r.card := by
  classical
  have hρ : 0 ≤ (1 - 1 / M : ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_one (by exact_mod_cast hM : 0 < (M : ℝ))).mpr (by exact_mod_cast hM)
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, hmem, hrem⟩ := ih
    let rem := r.filter fun b => ∀ a ∈ l, ¬hit a b
    obtain ⟨a, ha, hstep⟩ := cover_step s hs rem hit hM fun b hb => h b (mem_filter.mp hb).1
    refine ⟨a :: l, by simp [hl], by simpa [ha] using hmem, ?_⟩
    have he : (r.filter fun b => ∀ c ∈ a :: l, ¬hit c b) =
        rem.filter fun b => ¬hit a b := by
      ext b
      simp [rem, and_comm, and_left_comm]
    rw [he]
    calc
      _ ≤ (1 - 1 / (M : ℝ)) * rem.card := hstep
      _ ≤ (1 - 1 / (M : ℝ)) * ((1 - 1 / (M : ℝ)) ^ n * r.card) :=
        mul_le_mul_of_nonneg_left hrem hρ
      _ = _ := by rw [pow_succ]; ring

private theorem half_after_block {M : ℕ} (hM : 0 < M) :
    (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hρ : 0 ≤ (1 - 1 / M : ℝ) := sub_nonneg.mpr
    ((div_le_one hm).mpr (by exact_mod_cast hM))
  have ha : (0 : ℝ) ≤ 1 / M := by positivity
  have hp := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / M by linarith) M
  have htwo : (2 : ℝ) ≤ (1 + 1 / M) ^ M := by
    rw [mul_div_cancel₀ _ hm.ne'] at hp
    linarith
  have hprod : (1 - 1 / (M : ℝ)) * (1 + 1 / M) ≤ 1 := by
    nlinarith only [sq_nonneg (1 / (M : ℝ))]
  have hpow := pow_le_pow_left₀ (mul_nonneg hρ (by positivity)) hprod M
  rw [mul_pow, one_pow] at hpow
  nlinarith only [hpow, mul_le_mul_of_nonneg_left htwo (pow_nonneg hρ M)]

/-- Greedy covering from a uniform lower bound on each request's match probability. -/
theorem exists_finite_cover {A E : Type*} [DecidableEq A] (s : Finset A) (hs : s.Nonempty)
    (requests : Finset E) (hit : A → E → Prop) [∀ a b, Decidable (hit a b)]
    {M r : ℕ} (hM : 0 < M) (hcard : requests.card ≤ 2 ^ r)
    (h : ∀ b ∈ requests, s.card ≤ M * (s.filter fun a => hit a b).card) :
    ∃ masks ⊆ s, masks.card ≤ M * (r + 1) ∧
      ∀ b ∈ requests, ∃ a ∈ masks, hit a b := by
  classical
  obtain ⟨l, hl, hmem, hrem⟩ := cover_steps s hs requests hit hM h (M * (r + 1))
  have hc : (requests.card : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hcard
  have hsmall : ((requests.filter fun b => ∀ a ∈ l, ¬hit a b).card : ℝ) < 1 := by
    have hh := half_after_block hM
    have h₀ : 0 ≤ (1 - 1 / (M : ℝ)) := by
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hM))
    calc
      _ ≤ ((1 - 1 / (M : ℝ)) ^ M) ^ (r + 1) * requests.card := by
        rw [← pow_mul]
        exact hrem
      _ ≤ (1 / 2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ r :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg h₀ _) hh _) hc (by positivity) (by positivity)
      _ = 1 / 2 := by rw [pow_succ, ← mul_comm (1 / 2 : ℝ), mul_assoc, ← mul_pow]; norm_num
      _ < _ := by norm_num
  have he : (requests.filter fun b => ∀ a ∈ l, ¬hit a b) = ∅ := by
    apply card_eq_zero.mp
    have hnat : (requests.filter fun b => ∀ a ∈ l, ¬hit a b).card < 1 := by
      exact_mod_cast hsmall
    omega
  refine ⟨l.toFinset, fun a ha => hmem a (List.mem_toFinset.mp ha),
    (List.toFinset_card_le l).trans_eq hl, ?_⟩
  intro b hb
  have hm : ¬ (∀ a ∈ l, ¬hit a b) := by
    intro ha
    have hp : b ∈ requests.filter (fun b => ∀ a ∈ l, ¬hit a b) := mem_filter.mpr ⟨hb, ha⟩
    rw [he] at hp
    exact notMem_empty _ hp
  push Not at hm
  obtain ⟨a, ha, hm⟩ := hm
  exact ⟨a, List.mem_toFinset.mpr ha, hm⟩

/-- A positive second moment and a bound on its ratio to the square of
the first moment guarantee that a fraction of the samples have a hit. -/
private theorem hit_card_of_second_moment {A : Type*} (s : Finset A) (z : A → ℕ)
    {M : ℕ} (hp : 0 < ∑ a ∈ s, z a ^ 2)
    (h : s.card * (∑ a ∈ s, z a ^ 2) ≤ M * (∑ a ∈ s, z a) ^ 2) :
    s.card ≤ M * (s.filter fun a => 0 < z a).card := by
  let hit := s.filter fun a => 0 < z a
  have hsum : ∑ a ∈ hit, z a = ∑ a ∈ s, z a :=
    sum_subset (filter_subset _ _) (fun a ha hz => by
      have hn : ¬ 0 < z a := fun h => hz (mem_filter.mpr ⟨ha, h⟩)
      omega)
  have hsq := sum_mul_sq_le_sq_mul_sq hit (fun _ => (1 : ℕ)) z
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum] at hsq
  have hsub : (∑ a ∈ hit, z a ^ 2) ≤ ∑ a ∈ s, z a ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ M * (∑ a ∈ s, z a) ^ 2 := h
    _ ≤ M * (hit.card * ∑ a ∈ hit, z a ^ 2) := Nat.mul_le_mul_left _ hsq
    _ ≤ M * (hit.card * ∑ a ∈ s, z a ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
    _ = _ := by rw [Nat.mul_assoc]

/-- Cover finitely many requests when a sample can offer several routes.
A bound on the second moment of the number of successful routes controls
the number of samples needed in the cover. -/
theorem exists_second_moment_cover {A E : Type*} [DecidableEq A] (s : Finset A)
    (hs : s.Nonempty) (requests : Finset E) (routes : A → E → ℕ)
    {M r : ℕ} (hM : 0 < M) (hcard : requests.card ≤ 2 ^ r)
    (hpos : ∀ e ∈ requests, 0 < ∑ a ∈ s, routes a e ^ 2)
    (h : ∀ e ∈ requests, s.card * (∑ a ∈ s, routes a e ^ 2) ≤
      M * (∑ a ∈ s, routes a e) ^ 2) :
    ∃ samples ⊆ s, samples.card ≤ M * (r + 1) ∧
      ∀ e ∈ requests, ∃ a ∈ samples, 0 < routes a e :=
  exists_finite_cover s hs requests (fun a e => 0 < routes a e) hM hcard fun e he =>
    hit_card_of_second_moment s (fun a => routes a e) (hpos e he) (h e he)

variable {I : Type*} [DecidableEq I]

private theorem matching_masks (rows forced wanted : Finset I) (hf : forced ⊆ rows) :
    2 ^ (rows.card - forced.card) ≤
      (rows.powerset.filter fun mask => mask ∩ forced = wanted ∩ forced).card := by
  rw [← card_sdiff_of_subset hf, ← card_powerset]
  apply card_le_card_of_injOn (fun free => free ∪ (wanted ∩ forced))
  · intro free hfree
    have hsub := mem_powerset.mp hfree
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset (hsub.trans sdiff_subset)
      (inter_subset_right.trans hf)), ?_⟩
    ext i
    have hnot (hi : i ∈ free) : i ∉ forced := (mem_sdiff.mp (hsub hi)).2
    constructor
    · intro hi
      rcases (mem_union.mp ((mem_inter.mp hi).1)) with hfree | hw
      · exact (hnot hfree ((mem_inter.mp hi).2)).elim
      · exact hw
    · intro hi
      exact mem_inter.mpr ⟨mem_union_right _ hi, (mem_inter.mp hi).2⟩
  · intro a ha b hb he
    have disj {r : Finset I} (hr : r ∈ (rows \ forced).powerset) :
        (r ∪ (wanted ∩ forced)) \ forced = r := by
      ext i
      have hm : i ∈ r → i ∉ forced := fun hi => (mem_sdiff.mp ((mem_powerset.mp hr) hi)).2
      simp only [mem_sdiff, mem_union, mem_inter]
      tauto
    simpa only [disj ha, disj hb] using congrArg (fun mask => mask \ forced) he

/-- Each request specifies values on at most `k` coordinates. The covering
family works for all such requests, including on a shorter final strip. -/
theorem exists_cover (rows : Finset I) (k : ℕ) :
    ∃ masks : Finset (Finset I), masks ⊆ rows.powerset ∧
      masks.card ≤ 2 ^ k * (2 * rows.card + 1) ∧
      ∀ forced ⊆ rows, forced.card ≤ k → ∀ wanted : Finset I,
        ∃ mask ∈ masks, mask ∩ forced = wanted ∩ forced := by
  classical
  let s := rows.powerset
  let requests := (s ×ˢ s).filter fun b => b.1.card ≤ k
  let hit (mask : Finset I) (b : Finset I × Finset I) := mask ∩ b.1 = b.2 ∩ b.1
  have h (b : Finset I × Finset I) (hb : b ∈ requests) :
      s.card ≤ 2 ^ k * (s.filter fun a => hit a b).card := by
    obtain ⟨hb, hk⟩ := mem_filter.mp hb
    have hf := mem_powerset.mp (mem_product.mp hb).1
    calc
      _ = 2 ^ b.1.card * 2 ^ (rows.card - b.1.card) := by
        dsimp [s]
        rw [card_powerset, ← pow_add, Nat.add_sub_of_le (card_le_card hf)]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
        (matching_masks rows b.1 b.2 hf)
  have hc : requests.card ≤ 2 ^ (2 * rows.card) := by
    calc
      _ ≤ (s ×ˢ s).card := card_filter_le _ _
      _ = _ := by simp [s, two_mul, pow_add]
  obtain ⟨masks, hm, hsize, hcover⟩ := exists_finite_cover s ⟨∅, by simp [s]⟩ requests hit
    (M := 2 ^ k) (by positivity) hc h
  refine ⟨masks, hm, hsize, ?_⟩
  intro forced hf hk wanted
  let req := (forced, wanted ∩ forced)
  have hr : req ∈ requests := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr hf, mem_powerset.mpr (inter_subset_right.trans hf)⟩, hk⟩
  obtain ⟨a, ha, hc⟩ := hcover req hr
  exact ⟨a, ha, by simpa [hit, req, inter_assoc] using hc⟩

end Rubik.BinaryMaskCover
