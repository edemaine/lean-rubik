module

public import Rubik.Slotnet61LookaheadParameters
public import Rubik.Slotnet61SortTime
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! The larger constants in the refined stage widths change the number
of radix passes per sub-strip. The sum of those passes is still quadratic. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Filter
open scoped Topology

theorem default_width_bounds (i : Fin 61) (u : ℕ) :
    90112 * u ≤ blockWidth i u ∧ blockWidth i u ≤ 15000 * (90112 * u) := by
  have h := (by decide : ∀ i : Fin 61, 90112 ≤ (defaultParameters i).width ∧
    (defaultParameters i).width ≤ 15000 * 90112) i
  constructor
  · exact Nat.mul_le_mul_right u h.1
  · change (defaultParameters i).width * u ≤ _
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right u h.2

private theorem denseWidth_eventually :
    ∀ᶠ n : ℕ in atTop,
      n.log2 + 1 ≤ 2 * (90112 * integerWidthUnitFor 90112 n) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hratio := (width_ratio_tendsto (b := 90112) (by decide)).comp hcast
  filter_upwards [(tendsto_order.mp hratio).1 (1 / 2) (by norm_num), eventually_ge_atTop (2 : ℕ)]
    with n hr hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < lg (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hr' : (1 / 2 : ℝ) * lg (n : ℝ) < denseWidthFor 90112 (n : ℝ) :=
    (lt_div_iff₀ hl).mp hr
  have hlog := (log2_floor_bounds (x := (n : ℝ)) (by linarith)).1
  rw [Nat.floor_natCast] at hlog
  have hlt : (n.log2 : ℝ) < 2 * (90112 * (integerWidthUnitFor 90112 n : ℝ)) := by
    simp only [denseWidthFor, widthUnitFor, Nat.floor_natCast, Nat.cast_mul, Nat.cast_ofNat] at hr'
    linarith
  exact_mod_cast hlt

private theorem scaled_unit_le_log (b n : ℕ) : b * integerWidthUnitFor b n ≤ n.log2 := by
  unfold integerWidthUnitFor
  rw [Nat.mul_comm]
  exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)

theorem radix_time_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ D : Finset (Fin m),
      let u := integerWidthUnitFor 90112 (m + 1)
      let W := (176 * integerWidthUnit (m + 1)) ^ 2
      gridSortTimeFor (fun i => blockWidth i u) W D ≤
        (183 * ((15000 + 2) * 37 + 5)) * (m + 1) ^ 2 := by
  have ht : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [ht.eventually denseWidth_eventually, ht.eventually integerWidthUnit_admissible]
    with m hlog hb
  intro D u W
  have hwidth := scaled_unit_le_log 90112 (m + 1)
  have hn : (m + 1).log2 ≤ m + 1 := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..
  have hbig : 2 ≤ 176 * integerWidthUnit (m + 1) := by have := hb.1; omega
  have hsq : 2 * (176 * integerWidthUnit (m + 1)) ≤ W := by
    simpa only [W, pow_two] using Nat.mul_le_mul_right (176 * integerWidthUnit (m + 1)) hbig
  have hu : 0 < 90112 * u := by change (m + 1).log2 + 1 ≤ 2 * (90112 * u) at hlog; omega
  have hW : 90112 * u ≤ W := hwidth.trans (by have := hb.2.2; omega)
  exact gridSortTimeFor_le D _ hu hW (hwidth.trans hn) (fun i => default_width_bounds i u) hlog

end Rubik.Cube.Slotnet61.Lookahead
