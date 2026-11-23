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

private theorem entropy_gap (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (cubeCountingConstant - ε) * (lg (9 * side m + 1) / lg (side m)) -
        (((m : ℝ) ^ 2 - m) * lg orbitColorCount / side m ^ 2) < -(ε / 2) := by
  have ht :
      Tendsto (fun x : ℝ =>
        (cubeCountingConstant - ε) * (lg (9 * side x + 1) / lg (side x)) -
          ((x ^ 2 - x) * lg orbitColorCount / side x ^ 2)) atTop (𝓝 (-ε)) := by
    simpa using ((lg_ratio.comp side_atTop).const_mul (cubeCountingConstant - ε)).sub orbit_rate
  exact tendsto_natCast_atTop_atTop.eventually
    ((tendsto_order.mp ht).2 (-(ε / 2)) (by linarith))


/-- Fraction of all reachable configurations at distance at most `L`. -/
noncomputable def shortFraction (m L : ℕ) : ℝ :=
  (Nat.card {q : State m // Within L q} : ℝ) / Nat.card (ReachableState m)

private theorem orbitColorCount_pos : 0 < orbitColorCount := by decide

private theorem fraction_le_exponential (ε : ℝ) (hε : 0 < ε) (radius : ℕ → ℕ)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * side m ^ 2 / lg (side m)) :
    ∀ᶠ m : ℕ in atTop, shortFraction m (radius m) ≤ (2 : ℝ) ^ (-(ε / 2) * side m ^ 2) := by
  filter_upwards [entropy_gap ε hε, hRadius] with m hgap hL
  have hn : 1 < side (m : ℝ) := by unfold side; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlg : 0 < lg (side (m : ℝ)) := Real.logb_pos (by norm_num) hn
  have hbase : 0 < 9 * side (m : ℝ) + 1 := by positivity
  have hlogBase : 0 ≤ lg (9 * side (m : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hK : 0 < (orbitColorCount : ℝ) := by exact_mod_cast orbitColorCount_pos
  let area := m ^ 2 - m
  have ha : m ≤ m ^ 2 := by
    cases m with
    | zero => decide
    | succ m => simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left (m + 1) (show 1 ≤ m + 1 by omega)
  have hA : (area : ℝ) = (m : ℝ) ^ 2 - m := by simp [area, Nat.cast_sub ha]
  have hball :
      (Nat.card {q : State m // Within (radius m) q} : ℝ) ≤ (9 * side (m : ℝ) + 1) ^ radius m := by
    simpa [side, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le.mpr (cube_ball_card_le m (radius m)) :
        (Nat.card {q : State m // Within (radius m) q} : ℝ) ≤
          (((9 * (2 * (m + 1)) + 1) ^ radius m : ℕ) : ℝ))
  have htotal : (orbitColorCount : ℝ) ^ area ≤ (Nat.card (ReachableState m) : ℝ) := by
    exact_mod_cast (card_reachable_ge m)
  have hpow : 0 < (orbitColorCount : ℝ) ^ area := pow_pos hK _
  have hexponent :
      lg (9 * side (m : ℝ) + 1) * (radius m : ℝ) - lg orbitColorCount * area ≤
        -(ε / 2) * side (m : ℝ) ^ 2 := by
    calc
      _ ≤ lg (9 * side (m : ℝ) + 1) *
          ((cubeCountingConstant - ε) * side (m : ℝ) ^ 2 / lg (side (m : ℝ))) -
          lg orbitColorCount * area := by gcongr
      _ = ((cubeCountingConstant - ε) * (lg (9 * side (m : ℝ) + 1) / lg (side (m : ℝ))) -
          (((m : ℝ) ^ 2 - m) * lg orbitColorCount / side (m : ℝ) ^ 2)) * side (m : ℝ) ^ 2 := by
        rw [hA]
        have hside : side (m : ℝ) ≠ 0 := by unfold side; positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hgap.le (sq_nonneg _)
  unfold shortFraction
  calc
    _ ≤ (9 * side (m : ℝ) + 1) ^ radius m / (orbitColorCount : ℝ) ^ area :=
      div_le_div_of_nonneg_left (by positivity) hpow htotal |>.trans' (div_le_div_of_nonneg_right hball
        (hpow.le.trans htotal))
    _ = (2 : ℝ) ^ (lg (9 * side (m : ℝ) + 1) * (radius m : ℝ) - lg orbitColorCount * area) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num)]
      unfold lg
      rw [Real.rpow_logb (by norm_num) (by norm_num) hbase,
        Real.rpow_logb (by norm_num) (by norm_num) hK, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

/-- The fraction of states whose optimal move count is at most any fixed
coefficient below the counting constant tends to zero. -/
theorem lower_bound_almost_all (ε : ℝ) (hε : 0 < ε) (radius : ℕ → ℕ)
    (hRadius : ∀ᶠ m in atTop, (radius m : ℝ) ≤
      (cubeCountingConstant - ε) * side m ^ 2 / lg (side m)) :
    Tendsto (fun m => shortFraction m (radius m)) atTop (𝓝 0) := by
  have hside := side_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => -(ε / 2) * side m ^ 2) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by linarith)).mpr
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hside)
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold shortFraction; positivity)
    (fraction_le_exponential ε hε radius hRadius) ?_
  exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hp

end Rubik.Cube
