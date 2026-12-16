module

public import Rubik.FlatJointSolver
public import Rubik.FlatFourChoiceAsymptotics
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Round the common strip width down to a whole number of blocks. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open Filter Cube.Slotnet61
open scoped Topology

def unitFor (t m : ℕ) : ℕ := integerWidthUnitFor (blockBits t) m

noncomputable def coefficient : ℝ := 34349 / 53152

theorem coefficient_lt_four_choice : coefficient < FourChoice.coefficient := by
  norm_num [coefficient, FourChoice.coefficient]

theorem coefficient_ratio_lt : coefficient / flatCountingConstant < 100000054 / 100000000 := by
  have hp : (2 : ℝ) ^ (42047 : ℕ) < (6 : ℝ) ^ (16266 : ℕ) := by
    exact_mod_cast (by decide +kernel : (2 : ℕ) ^ 42047 < 6 ^ 16266)
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hp
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  have hc : (42047 / 65064 : ℝ) < flatCountingConstant := by
    unfold flatCountingConstant lg
    norm_num at h ⊢
    linarith
  apply (div_lt_iff₀ (show 0 < flatCountingConstant by linarith)).mpr
  norm_num [coefficient]
  linarith

private theorem width_eq (t u : ℕ) :
    (width t u : ℝ) = (39864 / 4907 : ℝ) * (blockBits t * u : ℕ) := by
  simp only [width, blockRows, blockBits, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem width_eventually {t : ℕ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, 0 < unitFor t m ∧ width t (unitFor t m) ≤ m ∧
      m.log2 + 1 ≤ 2 * width t (unitFor t m) :=
  by
    have hbits : 0 < blockBits t := by unfold blockBits; positivity
    have castLim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have wr := (width_ratio_tendsto hbits).comp castLim
    filter_upwards [(widthUnitFor_tendsto hbits).comp castLim |>.eventually_gt_atTop 0,
      (tendsto_order.mp wr).1 (1 / 2) (by norm_num),
      castLim.eventually (tendsto_order.mp log_div_tendsto |>.2 (1 / 9) (by norm_num)),
      castLim.eventually stripWidth_le_lg, eventually_ge_atTop (2 : ℕ)]
      with m hu hratio hlog hstrip hm
    have he : denseWidthFor (blockBits t) (m : ℝ) = blockBits t * unitFor t m := by
      simp [denseWidthFor, widthUnitFor, unitFor]
    simp only [Function.comp_def, widthUnitFor, Nat.floor_natCast] at hu
    have hx₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hx : 0 < (m : ℝ) := by positivity
    have hl : 0 < lg (m : ℝ) := Real.logb_pos (by norm_num) (by linarith)
    have hd : (denseWidthFor (blockBits t) (m : ℝ) : ℝ) ≤ lg (m : ℝ) :=
      (by exact_mod_cast denseWidthFor_le (blockBits t) hx₂ :
        (denseWidthFor (blockBits t) (m : ℝ) : ℝ) ≤ stripWidth _).trans hstrip
    have hwidth : (width t (unitFor t m) : ℝ) ≤ m := by
      have hlog' := (div_lt_iff₀ hx).mp hlog
      rw [width_eq, ← he]
      change (39864 / 4907 : ℝ) * (denseWidthFor (blockBits t) (m : ℝ) : ℝ) ≤ _
      linarith
    have hr : (1 / 2 : ℝ) * lg (m : ℝ) < (denseWidthFor (blockBits t) (m : ℝ) : ℝ) :=
      (lt_div_iff₀ hl).mp hratio
    have hn := (log2_floor_bounds (x := (m : ℝ)) (by linarith)).1
    rw [Nat.floor_natCast] at hn
    have hn' : (m.log2 : ℝ) < 2 * (width t (unitFor t m) : ℝ) := by
      rw [width_eq, ← he]
      linarith
    exact ⟨hu, by exact_mod_cast hwidth, by exact_mod_cast hn'⟩

private theorem budget_le_real {m t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (hwu : width t u ≤ m) (hunit : u = widthUnitFor (blockBits t) (m : ℝ)) :
    (moveBudget m t u : ℝ) + 8 * m ≤
      realGridBudgetFor (blockBits t) (1 / 2) (4 * coefficient) 0 (m : ℝ) := by
  let x : ℝ := m
  let w : ℝ := width t u
  let d : ℝ := (blockBits t * u : ℕ)
  let A : ℝ := (2 : ℝ) ^ (blockBits t * u)
  have hw : 0 < w := by unfold w width blockRows; positivity
  have hw' : w ≤ x := by unfold w x; exact_mod_cast hwu
  have hx : 0 ≤ x := hw.le.trans hw'
  have ha : 0 ≤ A := by positivity
  have hws : (x / w + 2) * w ≤ 3 * x := by
    rw [add_mul, div_mul_cancel₀ _ hw.ne']
    linarith
  have hd : 0 < d := by unfold d blockBits; positivity
  have hlead : 21 * (x / w) = 4 * coefficient * (x / d) := by
    have he : w = (39864 / 4907 : ℝ) * d := width_eq _ _
    rw [he]
    unfold coefficient
    field_simp
    ring
  calc
    _ ≤ 21 * ((x / w + 2) * (x + 4 * w * A) + 2 * x) + 8 * x := by
      simp only [moveBudget, patternCap, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      change 21 * ((((m / width t u : ℕ) : ℝ) + 2) * (x + 4 * w * A) + 2 * x) + 8 * x ≤ _
      gcongr
      exact Nat.cast_div_le
    _ = x * (4 * coefficient * (x / d) + 92) + 84 * ((x / w + 2) * w) * A := by
      linear_combination x * hlead
    _ ≤ x * (4 * coefficient * (x / d) + 92 + 252 * A) := by
      have haux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hws (by norm_num : (0 : ℝ) ≤ 84)) ha
      linarith only [haux, show x * (4 * coefficient * (x / d) + 92 + 252 * A) =
        x * (4 * coefficient * (x / d) + 92) + 84 * (3 * x) * A by ring]
    _ ≤ _ := by
      have hρ : 0 ≤ (1 / 2 : ℝ) ^ u := by positivity
      have ht : 92 + 252 * A ≤ 61 * (808 + 208 * A + 208 * x * (1 / 2 : ℝ) ^ u) := by
        nlinarith only [ha, mul_nonneg hx hρ]
      have hmain := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ht : 4 * coefficient * (x / d) + _ ≤ _) hx
      rw [add_assoc]
      apply hmain.trans
      have hd' : (denseWidthFor (blockBits t) x : ℝ) = d := by unfold denseWidthFor d x; rw [← hunit]
      have ha' : (2 : ℝ) ^ denseWidthFor (blockBits t) x = A := by unfold denseWidthFor A x; rw [← hunit]
      unfold realGridBudgetFor
      rw [hd', ha', show widthUnitFor (blockBits t) (m : ℝ) = u from hunit.symm]
      have hnon : 0 ≤ (x / (superWidth x : ℝ) + 1) * (61 * (4 * x + 404)) + 0 * x +
          144 * x * superWidth x := by positivity
      linarith

theorem budget_eventually {t : ℕ} (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (moveBudget m t (unitFor t m) : ℝ) + 8 * m ≤
      (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  have hb : 0 < blockBits t := by unfold blockBits; positivity
  have h := realGridBudgetFor_normalized_tendsto (b := blockBits t) hb
    (ρ := 1 / 2) (by norm_num) (by norm_num) (4 * coefficient) 0
  rw [show 4 * coefficient / 4 = coefficient by ring] at h
  filter_upwards [width_eventually ht, eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hε))]
    with m hw hm hlim
  have hx : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < (2 * (m : ℝ)) ^ 2 := by positivity
  have hlog : 0 < lg (2 * (m : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  refine (budget_le_real ht hw.1 hw.2.1 (by simp [unitFor, widthUnitFor])).trans ?_
  change realGridBudgetFor (blockBits t) (1 / 2) (4 * coefficient) 0 (m : ℝ) *
    lg (2 * (m : ℝ)) / (2 * (m : ℝ)) ^ 2 < coefficient + ε at hlim
  have hc := (div_lt_iff₀ hm').mp hlim
  exact (le_div_iff₀ hlog).mpr hc.le

theorem even_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : Sparse.Word m,
      ∃ word : Sparse.Word m, execute word (execute scramble (fun _ _ => solved)) = (fun _ _ => solved) ∧
        (word.length : ℝ) ≤ (coefficient + ε) * (2 * (m : ℝ)) ^ 2 / lg (2 * (m : ℝ)) := by
  obtain ⟨t, ht, ⟨p⟩⟩ := exists_portfolio
  filter_upwards [width_eventually ht, budget_eventually ht ε hε] with m hw hb
  intro scramble
  let q : Input m := fun i j => ⟨execute scramble (fun _ _ => solved) i j,
    execute_valid scramble (fun _ _ => solved) (fun _ _ => rfl) i j⟩
  refine ⟨solve p ht (unitFor t m) q, solve_correct p ht _ q, ?_⟩
  exact (by exact_mod_cast solve_length p ht hw.1 q : ((solve p ht (unitFor t m) q).length : ℝ) ≤
    moveBudget m t (unitFor t m)).trans ((le_add_of_nonneg_right (by positivity)).trans hb)

end Rubik.Flat.JointRouting
