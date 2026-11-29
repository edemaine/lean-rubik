module

public import Rubik.Slotnet59Execute
public import Rubik.WholeCube
import Mathlib.Tactic

/-! Complete the slotnet59 strip word by repairing the within-strip orbits
and adding the existing exceptional-piece solve. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Filter Finset
open scoped Topology

private def sameStripPairs (m w : ℕ) : Finset (Fin m × Fin m) :=
  (univ : Finset (Fin m)).offDiag.filter fun p => p.1.val / w = p.2.val / w

private theorem sameStripPairs_card (m w : ℕ) (hw : 0 < w) :
    (sameStripPairs m w).card ≤ m * w := by
  calc
    _ ≤ (univ : Finset (Fin m × Fin w)).card := by
      apply card_le_card_of_injOn
        (fun p : Fin m × Fin m => (p.1, ⟨p.2.val % w, Nat.mod_lt _ hw⟩))
      · intro p _
        exact mem_univ _
      · intro p hp q hq h
        have h₁ : p.1 = q.1 := congrArg (fun z : Fin m × Fin w => z.1) h
        have h₂ : p.2.val % w = q.2.val % w := congrArg (fun z => z.2.val) h
        have hdiv := (mem_filter.mp hp).2.symm.trans
          ((congrArg (fun z : Fin m => z.val / w) h₁).trans (mem_filter.mp hq).2)
        refine Prod.ext h₁ (Fin.ext ?_)
        calc
          p.2.val = w * (p.2.val / w) + p.2.val % w := (Nat.div_add_mod _ _).symm
          _ = w * (q.2.val / w) + q.2.val % w := by rw [hdiv, h₂]
          _ = q.2.val := Nat.div_add_mod _ _
    _ = _ := by simp

private theorem repairs_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, 144 * (x : ℝ) * (stripWidth (x : ℝ) : ℝ) ≤
      ε * (2 * (x : ℝ)) ^ 2 / lg (2 * (x : ℝ)) := by
  have hsmall : Tendsto (fun x : ℝ => 36 * ((lg x) ^ 2 / x + lg x / x)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => (lg x) ^ 2 / x) atTop (𝓝 0) :=
      Real.isLittleO_pow_logb_id_atTop.tendsto_div_nhds_zero
    have hlin : Tendsto (fun x : ℝ => lg x / x) atTop (𝓝 0) :=
      Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero
    simpa using (hsq.add hlin).const_mul (36 : ℝ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((tendsto_order.mp hsmall).2 _ hε),
    tendsto_natCast_atTop_atTop.eventually stripWidth_le_lg, eventually_ge_atTop (1 : ℕ)]
    with x hsmall hw hx
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : 0 < (x : ℝ) := by linarith
  have hlog : 0 < lg (2 * (x : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  have hsum : lg (2 * (x : ℝ)) = lg (x : ℝ) + 1 := by
    unfold lg
    rw [Real.logb_mul (by norm_num) hxpos.ne', Real.logb_self_eq_one (by norm_num), add_comm]
  apply (le_div_iff₀ hlog).mpr
  apply (div_le_iff₀ (by positivity : 0 < (2 * (x : ℝ)) ^ 2)).mp
  calc
    144 * (x : ℝ) * (stripWidth (x : ℝ) : ℝ) * lg (2 * (x : ℝ)) / (2 * (x : ℝ)) ^ 2 ≤
        144 * (x : ℝ) * lg (x : ℝ) * lg (2 * (x : ℝ)) / (2 * (x : ℝ)) ^ 2 := by
      gcongr
    _ = 36 * ((lg (x : ℝ)) ^ 2 / (x : ℝ) + lg (x : ℝ) / (x : ℝ)) := by
      rw [hsum]
      field_simp
      ring
    _ ≤ ε := hsmall.le

/-- A certificate for the ternary phase gives the (14.75 + arepsilon)
upper bound for all sufficiently large reachable even cubes. -/
theorem even_cube_upper (cover : FirstCover) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (59 / 4 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cross_strip_upper cover (ε / 3) hε')
  obtain ⟨P, hP⟩ := eventually_atTop.mp (Cube.linear_negligible exceptionalConstant (ε / 3) hε')
  obtain ⟨R, hR⟩ := eventually_atTop.mp (repairs_negligible (ε / 3) hε')
  obtain ⟨W, hW⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually stripWidth_eventually_pos)
  refine eventually_atTop.mpr ⟨max 1 (max N (max P (max R W))), ?_⟩
  intro m hm scramble
  let w := stripWidth ((m + 1 : ℕ) : ℝ)
  have hw : w > 0 := hW (m + 1) (by omega)
  have hsize : 0 < m := by omega
  obtain ⟨pre, hpre, hpreSolve⟩ := exceptional_preprocess scramble
  obtain ⟨main, hmainSolve, hmainFix, hmainLen⟩ := hN m (by omega) (scramble ++ pre)
  have hcat (u v : List (Move m)) (q : State m) : execute (u ++ v) q = execute v (execute u q) :=
    (centerGrid m faceIndex).execute_append u v q
  have hex (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
      execute (pre ++ main) (execute scramble solved) s = solved s := by
    rw [hcat, execute_of_fixed _ _ _ (hmainFix i s hs)]
    exact hpreSolve i s hs
  have hdone (i j : Fin m) (hij : i ≠ j) (hout : (i, j) ∉ sameStripPairs m w) :
      orbitColor i.succ j.succ (execute (pre ++ main) (execute scramble solved)) =
        orbitColor i.succ j.succ solved := by
    have hdiff : j.val / w ≠ i.val / w := by
      intro h
      exact hout (mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩, h.symm⟩)
    rw [hcat, ← hcat scramble pre]
    exact hmainSolve j i hdiff
  obtain ⟨word, hsolve, hlen⟩ := even_cube_finish_orbits hsize scramble (pre ++ main)
    (sameStripPairs m w) (fun _ hp => (mem_offDiag.mp (mem_filter.mp hp).1).2.2) hex hdone
  refine ⟨word, hsolve, ?_⟩
  let n : ℝ := 2 * ((m : ℝ) + 1)
  have hbpre : (pre.length : ℝ) ≤ (ε / 3) * n ^ 2 / lg n :=
    (Nat.cast_le.mpr hpre).trans (by simpa [n] using hP (m + 1) (by omega))
  have hbrepair : (144 : ℝ) * (sameStripPairs m w).card ≤ (ε / 3) * n ^ 2 / lg n := by
    have hcount : ((sameStripPairs m w).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (w : ℝ) := by
      exact_mod_cast (sameStripPairs_card m w hw).trans (Nat.mul_le_mul_right w (Nat.le_succ m))
    calc
      _ ≤ 144 * ((m + 1 : ℕ) : ℝ) * (w : ℝ) := by rw [mul_assoc]; gcongr
      _ ≤ _ := by simpa [n, w] using hR (m + 1) (by omega)
  calc
    (word.length : ℝ) ≤ (pre.length : ℝ) + main.length + 144 * (sameStripPairs m w).card := by
      have hc := (Nat.cast_le.mpr hlen : (word.length : ℝ) ≤ _)
      simpa only [List.length_append, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
    _ ≤ (ε / 3) * n ^ 2 / lg n + (59 / 4 + ε / 3) * n ^ 2 / lg n +
        (ε / 3) * n ^ 2 / lg n :=
      add_le_add (add_le_add hbpre hmainLen) hbrepair
    _ = _ := by change _ = (59 / 4 + ε) * n ^ 2 / lg n; ring

end Rubik.Cube.Slotnet59
