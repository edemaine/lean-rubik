module

public import Rubik.FlatTernaryGeometryTime
public import Rubik.FlatFourChoiceDeterministic
public import Rubik.FlatTernaryTailTableRAM
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Relate the strip width to the word size and sum per-strip row and column
work over the flat board. -/

@[expose] public section

namespace Rubik.Flat.FourChoice

export Rubik.Flat.Ternary (strip_count_mul_width_le strip_work_le)

open Filter Cube.Slotnet61
open scoped Topology

theorem integerUnit_eventually :
    ∀ᶠ m : ℕ in atTop,
      let u := integerWidthUnitFor 100000 m
      64 ≤ u ∧ wide u ≤ m ∧ m.log2 + 1 ≤ 2 * dense u := by
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := ((width_ratio_tendsto (b := 100000) (by decide)).comp hcast)
  have h64 := (widthUnitFor_tendsto (b := 100000) (by decide)).eventually_ge_atTop 64
  have hsmall := (tendsto_order.mp log_div_tendsto).2 (1 / 2 : ℝ) (by norm_num)
  filter_upwards [(tendsto_order.mp hr).1 (1 / 2) (by norm_num), hcast.eventually h64,
    hcast.eventually hsmall, hcast.eventually stripWidth_le_lg,
    eventually_ge_atTop (2 : ℕ)] with m hratio hu hlog hstrip hm
  have hunit : widthUnitFor 100000 (m : ℝ) = integerWidthUnitFor 100000 m := by
    simp [widthUnitFor]
  change 64 ≤ widthUnitFor 100000 (m : ℝ) at hu
  rw [hunit] at hu
  let u := integerWidthUnitFor 100000 m
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogpos : 0 < lg (m : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hlo : (1 / 2 : ℝ) * lg (m : ℝ) < (dense u : ℝ) := by
    have ht := (lt_div_iff₀ hlogpos).mp hratio
    simpa only [Function.comp_apply, denseWidthFor, hunit, dense, u] using ht
  have hhi : (dense u : ℝ) ≤ lg (m : ℝ) := by
    have hle := (by exact_mod_cast denseWidthFor_le 100000 hm₂ :
      (denseWidthFor 100000 (m : ℝ) : ℝ) ≤ stripWidth (m : ℝ)).trans hstrip
    simpa only [denseWidthFor, hunit, dense, u] using hle
  have hw : (wide u : ℝ) ≤ m := by
    have hz : lg (m : ℝ) < (1 / 2 : ℝ) * m := by
      apply (div_lt_iff₀ (show 0 < (m : ℝ) by linarith)).mp
      exact hlog
    simp only [wide, dense, Nat.cast_mul, Nat.cast_ofNat] at hhi ⊢
    linarith
  have hl := (log2_floor_bounds (x := (m : ℝ)) (by linarith)).1
  rw [Nat.floor_natCast] at hl
  have hd : (m.log2 : ℝ) < 2 * dense u := by linarith
  exact ⟨hu, by exact_mod_cast hw, by exact_mod_cast hd⟩

/-- At asymptotic widths the fixed-block padding costs at most twice the
number of rows in a full strip. -/
theorem padded_width_le {u : ℕ} (hu : 64 ≤ u) :
    BlockTable.blocks u * BlockTable.blockSize ≤ 2 * wide u := by
  unfold BlockTable.blocks BlockTable.blockSize wide
  omega

theorem tail_table_lengths_le {m u : ℕ} (hw : wide u ≤ m) :
    ∑ k : Fin 3, Rubik.Flat.Ternary.TailTableRAM.length (cap k u) (wide u) ≤ 6 * (m + 1) ^ 2 := by
  have hc (k : Fin 3) : cap k u ≤ wide u := by
    fin_cases k <;> simp [cap, wide] <;> omega
  calc
    _ ≤ ∑ _ : Fin 3, 2 * (m + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      unfold Rubik.Flat.Ternary.TailTableRAM.length
      calc
        _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul (by omega) (by have := hc k; omega)
        _ = _ := by ring
    _ = _ := by simp; ring

end Rubik.Flat.FourChoice
