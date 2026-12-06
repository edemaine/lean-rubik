module

public import Mathlib.Data.Finset.Powerset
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
  obtain ⟨l, hl, hmem, hrem⟩ := cover_steps s ⟨∅, by simp [s]⟩ requests hit
    (M := 2 ^ k) (by positivity) h (2 ^ k * (2 * rows.card + 1))
  let r := 2 * rows.card
  have hc : (requests.card : ℝ) ≤ (2 : ℝ) ^ r := by
    have hcard : requests.card ≤ 2 ^ r := by
      calc
        _ ≤ (s ×ˢ s).card := card_filter_le _ _
        _ = _ := by simp [s, r, two_mul, pow_add]
    exact_mod_cast hcard
  have hsmall : ((requests.filter fun b => ∀ a ∈ l, ¬hit a b).card : ℝ) < 1 := by
    have hh := half_after_block (M := 2 ^ k) (by positivity)
    have h₀ : 0 ≤ (1 - 1 / ((2 ^ k : ℕ) : ℝ)) := by
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.one_le_pow k 2 (by decide)))
    calc
      _ ≤ ((1 - 1 / ((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k)) ^ (r + 1) * requests.card := by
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
  intro forced hf hk wanted
  let req := (forced, wanted ∩ forced)
  have hr : req ∈ requests := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr hf, mem_powerset.mpr (inter_subset_right.trans hf)⟩, hk⟩
  have hm : ¬ (∀ a ∈ l, ¬hit a req) := by
    intro ha
    have hp : req ∈ requests.filter (fun b => ∀ a ∈ l, ¬hit a b) := mem_filter.mpr ⟨hr, ha⟩
    rw [he] at hp
    exact notMem_empty _ hp
  push Not at hm
  obtain ⟨a, ha, hm⟩ := hm
  exact ⟨a, List.mem_toFinset.mpr ha, by simpa [hit, req, inter_assoc] using hm⟩

end Rubik.BinaryMaskCover
