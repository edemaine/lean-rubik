module

public import Rubik.FlatBound
public import Rubik.Asymptotics
import Mathlib.Tactic

/-! The leading coefficient 1.5 for the even flat cube (§3.4). -/

@[expose] public section

namespace Rubik.Flat

open Filter
open scoped Topology

theorem flat_budget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth (m : ℝ)
      0 < w ∧ (((3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w))) : ℕ) : ℝ) ≤
        (3 / 2 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have ht : Tendsto (fun x : ℝ => 3 * (stageCost 0 2 2 x * lg (2 * x) / (2 * x) ^ 2))
      atTop (𝓝 (3 / 2 : ℝ)) := by
    convert (stageCost_normalized_tendsto 0 2 2 (by norm_num) (by norm_num)).const_mul (3 : ℝ)
      using 1; norm_num
  have hb : ∀ᶠ x : ℝ in atTop,
      3 * (stageCost 0 2 2 x * lg (2 * x) / (2 * x) ^ 2) < 3 / 2 + ε :=
    (tendsto_order.mp ht).2 _ (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    tendsto_natCast_atTop_atTop.eventually stripWidth_eventually_pos,
    eventually_ge_atTop (1 : ℕ)] with m hbound hw hm
  refine ⟨hw, ?_⟩
  let w := stripWidth (m : ℝ)
  change 0 < w at hw
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hside : 0 < 2 * (m : ℝ) := by positivity
  have hlog : 0 < lg (2 * (m : ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hreal : (((3 * ((m / w + 1) * (2 * m + 2 * w * 2 ^ w))) : ℕ) : ℝ) ≤
      3 * stageCost 0 2 2 m := by
    simp only [stageCost, zero_add, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    gcongr
    exact Nat.cast_div_le
  change 3 * (stageCost 0 2 2 (m : ℝ) * lg (2 * (m : ℝ)) / (2 * (m : ℝ)) ^ 2) <
    3 / 2 + ε at hbound
  rw [← mul_div_assoc, ← mul_assoc] at hbound
  have hb' := (div_lt_iff₀ (sq_pos_of_pos hside)).mp hbound
  exact hreal.trans ((le_div_iff₀ hlog).mpr hb'.le)

/-- The worst-case move count on even flat cubes of side length `2 * m`
is at most `(1.5 + ε) * (2 * m)^2 / lg (2 * m)` for sufficiently large `m`. -/
theorem flat_asymptotic_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move (Fin m) (Fin m)),
      let q := execute scramble (fun _ _ => solved)
      ∃ word : List (Move (Fin m) (Fin m)),
        execute word q = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (3 / 2 + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  filter_upwards [flat_budget_eventually ε hε] with m hm
  intro scramble
  obtain ⟨word, hs, hl⟩ := flat_reachable_solve scramble _ hm.1
  refine ⟨word, hs, le_trans ?_ hm.2⟩
  exact_mod_cast hl

end Rubik.Flat
