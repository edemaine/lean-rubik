module

public import Rubik.FlatJointCover
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Fixed block palettes with strict slack in the exponential rate. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open Finset Filter
open scoped Topology

abbrev ValidOrbit := {q : Orbit // valid q = true}
abbrev Request (B : ℕ) := Fin B → ValidOrbit

def blockRows (t : ℕ) : ℕ := 39864 * t
def blockBits (t : ℕ) : ℕ := 4907 * t

structure Portfolio (t : ℕ) where
  palettes : Bool → JointCover.Pass → Finset (Fin (blockRows t) → Bool)
  size : ∀ p k, (palettes p k).card ≤ 2 ^ blockBits t
  route : Bool → Request (blockRows t) → Fin (blockRows t) → JointCover.Pattern
  solves : ∀ p q i, run p (bitCode (route p q i)) (q i).val = solved
  uses : ∀ p q k, (fun i => route p q i k) ∈ palettes p k

private theorem mass_width : (278822 / 256019 : ℝ) ^ 39864 < 2 ^ 4907 := by
  rw [div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast overlap_rate_width

set_option exponentiation.threshold 39864 in
private theorem overhead_eventually :
    ∀ᶠ t : ℕ in atTop,
      (4194306 : ℝ) * (4 * (blockRows t : ℝ) + 1) * (278822 / 256019) ^ blockRows t ≤
        2 ^ blockBits t := by
  let z : ℝ := (278822 / 256019) ^ 39864 / 2 ^ 4907
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr mass_width
  have hlim : Tendsto (fun t : ℕ => (4194306 * (4 * 39864 * (t : ℝ) + 1)) * z ^ t)
      atTop (𝓝 0) := by
    convert ((tendsto_self_mul_const_pow_of_lt_one hz hz').const_mul (4194306 * (4 * 39864))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hz hz').const_mul 4194306) using 1
    · funext t; ring
    · simp
  filter_upwards [(tendsto_order.mp hlim).2 1 (by norm_num)] with t ht
  rw [blockRows, blockBits, pow_mul, pow_mul, Nat.cast_mul, Nat.cast_ofNat]
  apply (div_le_one (by positivity)).mp
  rw [mul_div_assoc, ← div_pow]
  rw [← mul_assoc (4 : ℝ) 39864 (t : ℝ)]
  exact ht.le

private theorem exists_palette {t : ℕ} (ht :
    (4194306 : ℝ) * (4 * (blockRows t : ℝ) + 1) * (278822 / 256019) ^ blockRows t ≤ 2 ^ blockBits t)
    (p : Bool) :
    ∃ palettes : JointCover.Pass → Finset (Fin (blockRows t) → Bool),
      (∀ k, (palettes k).card ≤ 2 ^ blockBits t) ∧
      ∀ q : Request (blockRows t), ∃ route : Fin (blockRows t) → JointCover.Pattern,
        (∀ i, run p (bitCode (route i)) (q i).val = solved) ∧
        ∀ k, (fun i => route i k) ∈ palettes k := by
  classical
  let B := blockRows t
  let l := ⌈2097152 * rate ^ B⌉₊
  have hl : 0 < l := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Nat.ceil_eq_zero]
    exact not_le_of_gt (show 0 < 2097152 * rate ^ B by unfold rate; positivity)
  have hrate : (1 : ℚ) ≤ rate := by norm_num [rate]
  have hceil : (l : ℚ) ≤ 2097153 * rate ^ B := by
    calc
      _ ≤ (⌊2097152 * rate ^ B⌋₊ : ℚ) + 1 := by exact_mod_cast Nat.ceil_le_floor_add_one _
      _ ≤ 2097152 * rate ^ B + 1 := by
        gcongr
        exact Nat.floor_le (by unfold rate; positivity)
      _ ≤ _ := by linarith only [one_le_pow₀ hrate (n := B)]
  have hlcap : 2 * (4 * B + 1) * l ≤ 2 ^ blockBits t := by
    have hceil' : (l : ℝ) ≤ 2097153 * (278822 / 256019 : ℝ) ^ B := by
      have hcast : ((l : ℚ) : ℝ) ≤ ((2097153 * rate ^ B : ℚ) : ℝ) := by exact_mod_cast hceil
      simpa [rate] using hcast
    have he : (2 * (4 * (B : ℝ) + 1)) * (l : ℝ) ≤ 2 ^ blockBits t := by
      calc
        _ ≤ (2 * (4 * (B : ℝ) + 1)) * (2097153 * (278822 / 256019 : ℝ) ^ B) := by gcongr
        _ = 4194306 * (4 * (B : ℝ) + 1) * (278822 / 256019 : ℝ) ^ B := by ring
        _ ≤ _ := ht
    exact_mod_cast he
  have hreq : (univ : Finset (Request B)).card ≤ 2 ^ (4 * B) := by
    have hs : Fintype.card ValidOrbit ≤ 16 := by
      have h := Fintype.card_le_of_injective (fun q : ValidOrbit => q.val) Subtype.val_injective
      simpa using h
    simp only [card_univ, Fintype.card_pi_const]
    rw [pow_mul]
    exact Nat.pow_le_pow_left hs _
  obtain ⟨palettes, hp, hq⟩ := JointCover.exists_palettes (univ : Finset (Request B))
    (fun q i => good p (q i).val) hl hreq (r := rate) (by unfold rate; positivity)
    (by simpa only [Fintype.card_fin] using Nat.le_ceil (2097152 * rate ^ B))
    (fun q _ i => good_nonempty p _ (q i).property)
    (fun q _ i s => rate_bound p _ (q i).property s)
  refine ⟨palettes, fun k => (hp k).trans hlcap, ?_⟩
  intro q
  obtain ⟨route, hr, hmem⟩ := hq q (mem_univ _)
  exact ⟨route, fun i => (mem_filter.mp (hr i)).2, hmem⟩

/-- A fixed block size and fixed routes suffice for every board size. -/
theorem exists_portfolio : ∃ t : ℕ, 0 < t ∧ Nonempty (Portfolio t) := by
  classical
  obtain ⟨t, ht, htpos⟩ := (overhead_eventually.and (eventually_ge_atTop 1)).exists
  have cover (p : Bool) := exists_palette ht p
  refine ⟨t, htpos, ⟨{
    palettes := fun p => (cover p).choose
    size := fun p => (cover p).choose_spec.1
    route := fun p q => ((cover p).choose_spec.2 q).choose
    solves := fun p q => ((cover p).choose_spec.2 q).choose_spec.1
    uses := fun p q => ((cover p).choose_spec.2 q).choose_spec.2 }⟩⟩

end Rubik.Flat.JointRouting
