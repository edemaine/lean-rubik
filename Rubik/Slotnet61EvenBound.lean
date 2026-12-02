module

public import Rubik.Slotnet61GridSelection
public import Rubik.Slotnet61Asymptotics
public import Rubik.Slotnet59Bound
import Mathlib.Tactic

/-! Combine sparse strip sorting with the existing exceptional and within-strip solves. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Filter Finset Slotnet59
open scoped Topology

theorem solve_even {m u W : ℕ} (hm : 2 ≤ m) (hu : 0 < u) (hW : 0 < W)
    (scramble : List (Move m)) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      (word.length : ℝ) ≤ gridBudget m u W + (exceptionalConstant : ℝ) * (m + 1) + 144 * m * W := by
  obtain ⟨pre, hpre, hpreSolve⟩ := exceptional_preprocess scramble
  let a := greedyGridRows u W (univ : Finset (Fin m)) (scramble ++ pre)
  have ha := greedyGridRows_budget hu hW (univ : Finset (Fin m)) (scramble ++ pre)
  let main := compileGrid u W (univ : Finset (Fin m))
    (choicesFor (scramble ++ pre ++ sampleRows a))
  let prefixWord := pre ++ sampleRows a ++ main
  let pairs := sameStripPairs m W
  have hcat (v w : List (Move m)) (q : State m) : execute (v ++ w) q = execute w (execute v q) :=
    (centerGrid m faceIndex).execute_append v w q
  have hex (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
      execute prefixWord (execute scramble solved) s = solved s := by
    dsimp only [prefixWord]
    rw [hcat, hcat,
      execute_of_fixed _ _ _ (compileGrid_fixes_oneDepth hm hu W univ _ i s hs),
      execute_of_fixed _ _ _ (sampleRows_fixes_exceptional hm a i s hs)]
    exact hpreSolve i s hs
  have hdone (i j : Fin m) (hij : i ≠ j) (hout : (i, j) ∉ pairs) :
      orbitColor i.succ j.succ (execute prefixWord (execute scramble solved)) =
        orbitColor i.succ j.succ solved := by
    have hdiff : j.val / W ≠ i.val / W := by
      intro h
      exact hout (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩, h.symm⟩)
    dsimp only [prefixWord]
    rw [hcat, ← hcat scramble (pre ++ sampleRows a), ← List.append_assoc]
    exact compileGrid_sorts hm hu W univ (scramble ++ pre ++ sampleRows a) j i
      (mem_univ j) (mem_univ i) hdiff
  obtain ⟨word, hsolve, hlen⟩ := even_cube_finish_orbits (by omega) scramble prefixWord pairs
    (fun _ hp => (mem_offDiag.mp (mem_filter.mp hp).1).2.2) hex hdone
  refine ⟨word, hsolve, ?_⟩
  have hlen' : (word.length : ℝ) ≤ pre.length + ((sampleRows a).length : ℝ) +
      main.length + 144 * pairs.card := by
    simpa only [prefixWord, List.length_append, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le.mpr hlen : (word.length : ℝ) ≤ _)
  have hpre' : (pre.length : ℝ) ≤ (exceptionalConstant : ℝ) * (m + 1) := by exact_mod_cast hpre
  have hp : (pairs.card : ℝ) ≤ (m : ℝ) * W := by exact_mod_cast sameStripPairs_card m W hW
  change ((sampleRows a).length : ℝ) + main.length ≤ _ at ha
  linarith only [hlen', hpre', hp, ha]

theorem realGridBudget_eventually (linear ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, realGridBudget linear x ≤
      (13884 / 1000 + ε) * (2 * x) ^ 2 / lg (2 * x) := by
  have hh := (tendsto_order.mp (realGridBudget_normalized_tendsto linear)).2
    (13884 / 1000 + ε) (by norm_num; linarith)
  filter_upwards [hh, eventually_gt_atTop (1 : ℝ)] with x hb hx
  have hlog : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
  have hx' : 0 < (2 * x) ^ 2 := by positivity
  apply (le_div_iff₀ hlog).mpr
  exact (div_le_iff₀ hx').mp hb.le

/-- Replacing the number of interior depths by the half side length preserves the budget. -/
theorem gridBudgetFor_le_real {m b : ℕ} {x ρ : ℝ} (hmx : (m : ℝ) ≤ x) (K coefficient : ℝ)
    (hc : 0 ≤ coefficient) (hρ : 0 ≤ ρ) :
    ((m : ℝ) * (coefficient * ((m : ℝ) / (b * widthUnitFor b x)) +
        61 * (808 + 208 * (2 : ℝ) ^ (b * widthUnitFor b x) + 208 * m * ρ ^ widthUnitFor b x)) +
      ((m : ℝ) / superWidth x + 1) * (61 * (4 * m + 404)) + m * sampleWordBound) + K * x + 144 * m * superWidth x ≤
      realGridBudgetFor b ρ coefficient (K + sampleWordBound) x := by
  have hx : 0 ≤ x := (Nat.cast_nonneg m).trans hmx
  have hsample : (m : ℝ) * sampleWordBound ≤ x * sampleWordBound := by gcongr
  simp only [realGridBudgetFor, denseWidthFor, Nat.cast_mul]
  have hmain :
      (m : ℝ) * ((coefficient) * ((m : ℝ) / (b * widthUnitFor b x)) +
          61 * (808 + 208 * (2 : ℝ) ^ (b * widthUnitFor b x) + 208 * m * ρ ^ widthUnitFor b x)) ≤
        x * ((coefficient) * (x / (b * widthUnitFor b x)) +
          61 * (808 + 208 * (2 : ℝ) ^ (b * widthUnitFor b x) + 208 * x * ρ ^ widthUnitFor b x)) := by
    gcongr
  have hpad : ((m : ℝ) / superWidth x + 1) * (61 * (4 * m + 404)) ≤
      (x / superWidth x + 1) * (61 * (4 * x + 404)) := by gcongr
  have hrep : (144 : ℝ) * m * superWidth x ≤ 144 * x * superWidth x := by gcongr
  exact (add_le_add (add_le_add (add_le_add (add_le_add hmain hpad) hsample)
    (le_refl (K * x))) hrep).trans_eq (by ring)

theorem gridBudgetOf_le_real {m : ℕ} {x : ℝ} (hmx : (m : ℝ) ≤ x) (K coefficient : ℝ)
    (hc : 0 ≤ coefficient) :
    ((m : ℝ) * (coefficient * ((m : ℝ) / (176 * widthUnit x)) +
        61 * (808 + 208 * (2 : ℝ) ^ (176 * widthUnit x) + 208 * m * (4095 / 4096 : ℝ) ^ widthUnit x)) +
      ((m : ℝ) / superWidth x + 1) * (61 * (4 * m + 404)) + m * sampleWordBound) + K * x + 144 * m * superWidth x ≤
      realGridBudgetOf coefficient (K + sampleWordBound) x :=
  gridBudgetFor_le_real hmx K coefficient hc (by norm_num)

theorem gridBudget_le_real {m : ℕ} {x : ℝ} (hmx : (m : ℝ) ≤ x) (K : ℝ) :
    gridBudget m (widthUnit x) (superWidth x) + K * x + 144 * m * superWidth x ≤
      realGridBudget (K + sampleWordBound) x := by
  exact gridBudgetOf_le_real hmx K (2118643350945574951 / 38149543369828800) (by norm_num)

/-- The unconditional bound for reachable even cubes. -/
theorem even_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  let K : ℝ := (exceptionalConstant : ℝ) + sampleWordBound
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (realGridBudget_eventually K ε hε),
    (widthUnit_tendsto.comp hx).eventually_gt_atTop 0, eventually_ge_atTop (2 : ℕ)] with m hbudget hu hm
  intro scramble
  let x : ℝ := (m : ℝ) + 1
  have hu' : 0 < widthUnit x := hu
  have hW : 0 < superWidth x := by unfold superWidth denseWidth; positivity
  obtain ⟨word, hsolve, hlen⟩ := solve_even hm hu' hW scramble
  have hmx : (m : ℝ) ≤ x := by dsimp [x]; linarith
  exact ⟨word, hsolve, hlen.trans ((gridBudget_le_real hmx exceptionalConstant).trans hbudget)⟩

end Rubik.Cube.Slotnet61
