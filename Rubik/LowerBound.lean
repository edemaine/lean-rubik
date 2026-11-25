module

public import Rubik.Independence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The counting lower bound applies to all but a vanishing fraction of states. -/

@[expose] public section

namespace Rubik.Cube

open Filter
open scoped Topology

/-- The side length in the model, extended to real inputs for the limit proofs. -/
def side (m : ℝ) : ℝ := 2 * (m + 1)

private theorem side_atTop : Tendsto side atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (0 : ℝ)] with x hx hx'
  unfold side
  linarith

private theorem lg_ratio :
    Tendsto (fun n : ℝ => lg (9 * n + 1) / lg n) atTop (𝓝 1) := by
  have hl := Real.tendsto_logb_atTop (b := 2) (by norm_num)
  have hi : Tendsto (fun n => (lg n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have hup : Tendsto (fun n : ℝ => 1 + lg 10 * (lg n)⁻¹) atTop (𝓝 1) := by
    simpa using (hi.const_mul (lg 10)).const_add (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hlog : 0 < lg n := Real.logb_pos (by norm_num) hn
    apply (le_div_iff₀ hlog).mpr
    rw [one_mul]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hlog : 0 < lg n := Real.logb_pos (by norm_num) hn
    have hb : lg (9 * n + 1) ≤ lg (10 * n) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have he : lg (10 * n) = lg 10 + lg n := Real.logb_mul (by norm_num) (by linarith)
    rw [he] at hb
    apply (div_le_iff₀ hlog).mpr
    calc
      _ ≤ lg 10 + lg n := hb
      _ = (1 + lg 10 * (lg n)⁻¹) * lg n := by field_simp; ring

private theorem orbit_rate :
    Tendsto (fun x : ℝ => (x ^ 2 - x) * lg orbitColorCount / side x ^ 2)
      atTop (𝓝 cubeCountingConstant) := by
  have hadd : Tendsto (fun x : ℝ => x + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with x hx
    linarith
  have hi : Tendsto (fun x : ℝ => (x + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hadd
  have h₁ : Tendsto (fun x : ℝ => 1 - 3 * (x + 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hi.const_mul (3 : ℝ))
  have h₂ : Tendsto (fun x : ℝ => 2 * ((x + 1)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul (2 : ℝ)
  have hf : Tendsto (fun x : ℝ => (1 - 3 * (x + 1)⁻¹ + 2 * ((x + 1)⁻¹) ^ 2) *
      (lg orbitColorCount / 4)) atTop (𝓝 cubeCountingConstant) := by
    simpa [cubeCountingConstant] using (h₁.add h₂).mul_const (lg orbitColorCount / 4)
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hx' : x + 1 ≠ 0 := by linarith
  unfold side
  field_simp
  ring

theorem side_add_atTop (offset : ℝ) :
    Tendsto (fun m : ℕ => side m + offset) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h := side_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp h) (b - offset)] with m hm
  exact sub_le_iff_le_add.mp hm

/-- A fixed addition to the side length leaves the center entropy rate unchanged. -/
theorem orbit_count_rate (offset : ℝ) (hoffset : 0 ≤ offset) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ 2 - m) * lg orbitColorCount / (side m + offset) ^ 2)
      atTop (𝓝 cubeCountingConstant) := by
  have h := orbit_rate.comp tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp (side_atTop.comp tendsto_natCast_atTop_atTop)
  have hshift : Tendsto (fun m : ℕ => 1 + offset * (side m)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul offset).const_add (1 : ℝ)
  have hratio := (hshift.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).pow 2
  have hmul : Tendsto
      (fun m : ℕ => (((m : ℝ) ^ 2 - m) * lg orbitColorCount / side m ^ 2) *
        ((1 + offset * (side m)⁻¹)⁻¹) ^ 2) atTop (𝓝 cubeCountingConstant) := by
    simpa using h.mul hratio
  apply hmul.congr
  intro m
  have hs : 0 < side (m : ℝ) := by unfold side; positivity
  have hu : 0 < side (m : ℝ) + offset := add_pos_of_pos_of_nonneg hs hoffset
  have hv : 0 < 1 + offset * (side (m : ℝ))⁻¹ := by positivity
  field_simp

/-- Fraction of all reachable configurations at distance at most `L`. -/
noncomputable def shortFraction (m L : ℕ) : ℝ :=
  (Nat.card {q : State m // Within L q} : ℝ) / Nat.card (ReachableState m)

private theorem fraction_le_exponential {size : ℕ → ℝ} {ball reachable radius : ℕ → ℕ}
    (hsize : Tendsto size atTop atTop)
    (horbit : Tendsto (fun m : ℕ => ((m : ℝ) ^ 2 - m) * lg orbitColorCount / size m ^ 2)
      atTop (𝓝 cubeCountingConstant))
    (hball : ∀ᶠ m in atTop, (ball m : ℝ) ≤ (9 * size m + 1) ^ radius m)
    (htotal : ∀ᶠ m in atTop, (orbitColorCount : ℝ) ^ (m ^ 2 - m) ≤ (reachable m : ℝ))
    (ε : ℝ) (hε : 0 < ε)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * size m ^ 2 / lg (size m)) :
    ∀ᶠ m : ℕ in atTop, (ball m : ℝ) / reachable m ≤ (2 : ℝ) ^ (-(ε / 2) * size m ^ 2) := by
  have ht : Tendsto
      (fun m : ℕ => (cubeCountingConstant - ε) * (lg (9 * size m + 1) / lg (size m)) -
        ((m : ℝ) ^ 2 - m) * lg orbitColorCount / size m ^ 2) atTop (𝓝 (-ε)) := by
    simpa using ((lg_ratio.comp hsize).const_mul (cubeCountingConstant - ε)).sub horbit
  have hgap := (tendsto_order.mp ht).2 (-(ε / 2)) (by linarith)
  filter_upwards [hgap, hRadius, (tendsto_atTop.mp hsize) 2, hball, htotal] with m hm hL hn hball htotal
  have hlg : 0 < lg (size m) := Real.logb_pos (by norm_num) (by linarith)
  have hbase : 0 < 9 * size m + 1 := by linarith
  have hlogBase : 0 ≤ lg (9 * size m + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hK : 0 < (orbitColorCount : ℝ) := by exact_mod_cast (show 0 < orbitColorCount by decide)
  let area := m ^ 2 - m
  have ha : m ≤ m ^ 2 := by
    cases m with
    | zero => decide
    | succ m => simpa only [pow_two, Nat.mul_one] using
        (Nat.mul_le_mul_left (m + 1) (show 1 ≤ m + 1 by omega))
  have hA : (area : ℝ) = (m : ℝ) ^ 2 - m := by simp [area, Nat.cast_sub ha]
  have hpow : 0 < (orbitColorCount : ℝ) ^ area := pow_pos hK _
  have hexponent :
      lg (9 * size m + 1) * (radius m : ℝ) - lg orbitColorCount * area ≤ -(ε / 2) * size m ^ 2 := by
    calc
      _ ≤ lg (9 * size m + 1) * ((cubeCountingConstant - ε) * size m ^ 2 / lg (size m)) -
          lg orbitColorCount * area := by gcongr
      _ = ((cubeCountingConstant - ε) * (lg (9 * size m + 1) / lg (size m)) -
          (((m : ℝ) ^ 2 - m) * lg orbitColorCount / size m ^ 2)) * size m ^ 2 := by
        rw [hA]
        have hs : size m ≠ 0 := by linarith
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)
  calc
    _ ≤ (9 * size m + 1) ^ radius m / (orbitColorCount : ℝ) ^ area :=
      div_le_div_of_nonneg_left (by positivity) hpow htotal |>.trans' (div_le_div_of_nonneg_right hball
        (hpow.le.trans htotal))
    _ = (2 : ℝ) ^ (lg (9 * size m + 1) * (radius m : ℝ) - lg orbitColorCount * area) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num)]
      unfold lg
      rw [Real.rpow_logb (by norm_num) (by norm_num) hbase,
        Real.rpow_logb (by norm_num) (by norm_num) hK, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

/-- The entropy lower bound only needs an alphabet count and independent center states. -/
theorem lower_bound_of_counts {size : ℕ → ℝ} {ball reachable radius : ℕ → ℕ}
    (hsize : Tendsto size atTop atTop)
    (horbit : Tendsto (fun m : ℕ => ((m : ℝ) ^ 2 - m) * lg orbitColorCount / size m ^ 2)
      atTop (𝓝 cubeCountingConstant))
    (hball : ∀ᶠ m in atTop, (ball m : ℝ) ≤ (9 * size m + 1) ^ radius m)
    (htotal : ∀ᶠ m in atTop, (orbitColorCount : ℝ) ^ (m ^ 2 - m) ≤ (reachable m : ℝ))
    (ε : ℝ) (hε : 0 < ε)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * size m ^ 2 / lg (size m)) :
    Tendsto (fun m => (ball m : ℝ) / reachable m) atTop (𝓝 0) := by
  have hp : Tendsto (fun m : ℕ => -(ε / 2) * size m ^ 2) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith)).mpr
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hsize)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity)
    (fraction_le_exponential hsize horbit hball htotal ε hε hRadius) ?_
  exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hp

/-- The fraction of states whose optimal move count is at most any fixed
coefficient below the counting constant tends to zero. -/
theorem lower_bound_almost_all (ε : ℝ) (hε : 0 < ε) (radius : ℕ → ℕ)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * side m ^ 2 / lg (side m)) :
    Tendsto (fun m => shortFraction m (radius m)) atTop (𝓝 0) := by
  unfold shortFraction
  refine lower_bound_of_counts (side_atTop.comp tendsto_natCast_atTop_atTop)
    (orbit_rate.comp tendsto_natCast_atTop_atTop) (Eventually.of_forall fun m => ?_)
    (Eventually.of_forall fun m => ?_) ε hε hRadius
  · simpa [side, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le.mpr (cube_ball_card_le m (radius m)) : (Nat.card {q : State m // Within (radius m) q} : ℝ) ≤
        (((9 * (2 * (m + 1)) + 1) ^ radius m : ℕ) : ℝ))
  · exact_mod_cast (card_reachable_ge m)

end Rubik.Cube
