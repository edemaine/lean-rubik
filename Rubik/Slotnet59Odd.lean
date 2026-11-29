module

public import Rubik.Slotnet59Bound
public import Rubik.OddWholeCube
import Mathlib.Tactic

/-! The odd solver uses the slotnet59 strip program on the padded cube,
omitting both layers corresponding to the odd middle slice. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Finset Filter

private theorem odd_execute_append {m : ℕ} (u v : List (Odd.Move m)) (q : Odd.State m) :
    Odd.execute (u ++ v) q = Odd.execute v (Odd.execute u q) := by
  unfold Odd.execute
  rw [eval_append]
  rfl

/-- Run the odd exceptional-piece solve, then sort and repair the ordinary
center orbits using only outer layers and nonmiddle slices. -/
theorem solve_odd (cover : FirstCover) {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (scramble : List (Odd.Move m)) :
    ∃ word : List (Odd.Move m),
      Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
      word.length ≤ Odd.exceptionalConstant * (m + 2) +
        59 * (((m + 2) / w + 1) * ((m + 2) + (82 + 60 * w) * 2 ^ w)) +
        144 * ((m + 1) * w) := by
  classical
  obtain ⟨pre, hpre, hfinish⟩ := Odd.exceptional_preprocess scramble
  let preState := Odd.execute pre (Odd.execute scramble Odd.solved)
  let padded := preState ∘ Odd.collapseSticker
  let scramble' := (scramble ++ pre).flatMap Odd.expandMove
  have hreach : execute scramble' solved = padded := by
    change execute scramble' (Odd.solved ∘ Odd.collapseSticker) = padded
    rw [Odd.execute_expandWord, odd_execute_append]
  let D := (univ : Finset (Fin (m + 1))).erase (Fin.last m)
  let pairs := (sameStripPairs (m + 1) w).filter fun p => p.1 ∈ D ∧ p.2 ∈ D
  have hroute (e d : Fin (m + 2)) : ∃ choice : OneTurnStage → Bool,
      eval id (stages.map fun t => colorOption t (choice t)) (faceIndex ∘ orbitColor e d padded) =
        Network.orbitTarget := by
    apply sorts_with_choices cover
    obtain ⟨p, hp⟩ := orbitColor_reordered e d scramble'
    exact ⟨p, by rw [← labeled_solved_orbit e d, ← hreach, hp]; rfl⟩
  choose choice hchoice using hroute
  let bits := fun t e d => choice e d t
  let main := plan (partitionStrips D w) (fun _ => bits)
  have hpadded (p : Cube.Sticker (m + 1))
      (h : ∃ i : Fin (m + 1), DepthsIn (fun x =>
        x = 0 ∨ x = i.succ ∨ x = Fin.last (m + 1)) p) :
      padded p = solved p := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd, hp⟩ := Odd.collapse_local_at hm i p hi
    exact hfinish d _ hd hp
  have hpairs (p : Fin (m + 1) × Fin (m + 1)) (hp : p ∈ pairs) : p.1 ≠ p.2 :=
    (mem_offDiag.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.2
  have hready (i j : Fin (m + 1)) (hij : i ≠ j) (hout : (i, j) ∉ pairs) :
      orbitColor i.succ j.succ (execute main (execute scramble' solved)) =
        orbitColor i.succ j.succ solved := by
    have he := execute_partitionStrips (w := w) D bits padded j i hij.symm
    dsimp only at he
    rw [hreach]
    by_cases hin : i ∈ D ∧ j ∈ D
    · have hdiff : j.val / w ≠ i.val / w := fun h =>
        hout (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩, h.symm⟩, hin⟩)
      rw [ite_eq_left ⟨hin.2, hin.1, hdiff⟩, hchoice i.succ j.succ,
        ← labeled_solved_orbit i.succ j.succ] at he
      funext k
      exact faceIndex_injective (congrFun he k)
    · rw [ite_eq_right (fun h => hin ⟨h.2.1, h.1⟩)] at he
      funext k
      refine (faceIndex_injective (congrFun he k)).trans ?_
      apply hpadded
      have hlast : i = Fin.last m ∨ j = Fin.last m := by
        by_contra hn
        have hi : i ≠ Fin.last m := fun h => hn (.inl h)
        have hj : j ≠ Fin.last m := fun h => hn (.inr h)
        exact hin ⟨by simpa [D] using hi, by simpa [D] using hj⟩
      rcases hlast with rfl | rfl
      · exact ⟨j, fun a => (Odd.speffz_depths (Fin.last m).succ j.succ k a).imp_right Or.symm⟩
      · exact ⟨i, Odd.speffz_depths i.succ (Fin.last m).succ k⟩
  have hex (i : Fin (m + 1)) (p : Sticker (m + 1)) (hi : OneDepth i.succ p) :
      execute main (execute scramble' solved) p = solved p := by
    rw [hreach, execute_of_fixed _ _ _ (partitionStrips_fixes_oneDepth D (by omega) bits i p hi)]
    exact hpadded p ⟨i, fun a => (hi a).imp_right Or.inl⟩
  let ordinaryMove (u : Move (m + 1)) := u.2.1.1 ≠ Fin.last (m + 1)
  obtain ⟨repair, hsolve, hrepair, hrepMoves⟩ :=
    finish_orbits_with (by omega) scramble' main ordinaryMove pairs hpairs hex hready (by
      intro p hp
      have hD := (mem_filter.mp hp).2
      obtain ⟨r, hl, ha, hf, hs⟩ := greedy_center_orbit_supported (Fin.succ_ne_zero _)
        (Fin.succ_ne_zero _) (fun he => hpairs p hp (Fin.succ_injective _ he)) (scramble' ++ main)
      refine ⟨r, hl, ha, hf, fun u hu => ?_⟩
      change u.2.1.1 ≠ Fin.last (m + 1)
      rcases hs u hu with he | he | he
      · rw [he]
        simpa only [Fin.castSucc_zero] using Fin.castSucc_ne_last (0 : Fin (m + 1))
      · intro h
        exact (mem_erase.mp hD.1).1 (Fin.succ_injective _ (he.symm.trans h))
      · intro h
        exact (mem_erase.mp hD.2).1 (Fin.succ_injective _ (he.symm.trans h)))
  let ordinary := main ++ repair
  have hmainMoves : ∀ u ∈ main, ordinaryMove u :=
    partitionStrips_avoids D bits (Fin.last m) (notMem_erase _ _)
  have hwords : ∀ u ∈ ordinary, ordinaryMove u :=
    fun u hu => (List.mem_append.mp hu).elim (hmainMoves u) (hrepMoves u)
  let suffix := ordinary.map Odd.collapseMove
  have hexpand : suffix.flatMap Odd.expandMove = ordinary := Odd.expand_collapse_word _ hwords
  refine ⟨pre ++ suffix, ?_, ?_⟩
  · rw [odd_execute_append]
    change Odd.execute suffix preState = Odd.solved
    funext p
    obtain ⟨s, rfl⟩ := Odd.collapseSticker_surjective m p
    have he := congrFun (Odd.execute_expandWord suffix preState) s
    rw [hexpand] at he
    change execute ordinary padded s = Odd.execute suffix preState (Odd.collapseSticker s) at he
    rw [← he, ← hreach]
    exact congrFun hsolve s
  · have hlen := plan_length_le (w := w) (partitionStrips D w) (fun _ => bits)
      (partitionStrips_count D w) (fun _ hs => partitionStrips_size D w hw hs)
    have hpcount : pairs.card ≤ (m + 1) * w :=
      (Finset.card_filter_le _ _).trans (sameStripPairs_card _ _ hw)
    have hs : suffix.length = main.length + repair.length := by simp [suffix, ordinary]
    rw [List.length_append, hs, Nat.add_assoc]
    exact Nat.add_le_add hpre (Nat.add_le_add hlen (hrepair.trans (Nat.mul_le_mul_left _ hpcount)))

private theorem padding_negligible (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      (2 * ((m : ℝ) + 2)) ^ 2 / lg (2 * ((m : ℝ) + 2)) ≤
        (1 + δ) * (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 / δ)] with m hm
  let n : ℝ := 2 * ((m : ℝ) + 1) + 1
  have hn : 1 < n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlg : 0 < lg n := Real.logb_pos (by norm_num) hn
  have hle : lg n ≤ lg (n + 1) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hn' : 3 / δ ≤ n := hm.trans (by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hδn := (div_le_iff₀ hδ).mp hn'
  have hscale : (n + 1) ^ 2 ≤ (1 + δ) * n ^ 2 := by
    nlinarith only [hn, mul_le_mul_of_nonneg_right hδn (by linarith : 0 ≤ n)]
  have he : 2 * ((m : ℝ) + 2) = n + 1 := by dsimp [n]; ring
  rw [he]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hlg hle).trans
    (div_le_div_of_nonneg_right hscale hlg.le)

/-- The odd side length has the same 59/4 leading constant. -/
theorem odd_cube_upper (cover : FirstCover) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m),
        Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (59 / 4 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let c : ℝ := 59 / 4 + ε / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let δ := (ε / 2) / c
  have hδ : 0 < δ := div_pos (by positivity) hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (OneTurnStrip.stageBudget_eventually 59 30 30 11 (ε / 6) (by positivity))
  obtain ⟨P, hP⟩ := eventually_atTop.mp
    (Cube.linear_negligible Odd.exceptionalConstant (ε / 6) (by positivity))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (repairs_negligible (ε / 6) (by positivity))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (padding_negligible δ hδ)
  refine eventually_atTop.mpr ⟨max 1 (max N (max P (max R S))), ?_⟩
  intro m hm scramble
  let w := stripWidth ((m + 2 : ℕ) : ℝ)
  let n : ℝ := 2 * ((m : ℝ) + 2)
  obtain ⟨hw, hbudget⟩ := hN (m + 2) (by omega)
  obtain ⟨word, hsolve, hl⟩ := solve_odd cover (by omega : 0 < m) hw scramble
  have hpre : ((Odd.exceptionalConstant * (m + 2) : ℕ) : ℝ) ≤ ε / 6 * n ^ 2 / lg n := by
    simpa [n] using hP (m + 2) (by omega)
  have hmain : ((59 * (((m + 2) / w + 1) * ((m + 2) + (82 + 60 * w) * 2 ^ w)) : ℕ) : ℝ) ≤
      (59 / 4 + ε / 6) * n ^ 2 / lg n := by
    norm_num at hbudget
    simpa [w, n] using hbudget
  have hrepair : ((144 * ((m + 1) * w) : ℕ) : ℝ) ≤ ε / 6 * n ^ 2 / lg n := by
    calc
      _ ≤ ((144 * ((m + 2) * w) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _ ≤ _ := by simpa [n, w, mul_assoc] using hR (m + 2) (by omega)
  have hfactor : c * (1 + δ) = 59 / 4 + ε := by
    change c * (1 + (ε / 2) / c) = _
    rw [mul_add, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
    dsimp [c]
    ring
  refine ⟨word, hsolve, ?_⟩
  calc
    _ ≤ ((Odd.exceptionalConstant * (m + 2) : ℕ) : ℝ) +
          ((59 * (((m + 2) / w + 1) * ((m + 2) + (82 + 60 * w) * 2 ^ w)) : ℕ) : ℝ) +
          ((144 * ((m + 1) * w) : ℕ) : ℝ) := by exact_mod_cast hl
    _ ≤ ε / 6 * n ^ 2 / lg n + (59 / 4 + ε / 6) * n ^ 2 / lg n + ε / 6 * n ^ 2 / lg n :=
      add_le_add (add_le_add hpre hmain) hrepair
    _ = c * (n ^ 2 / lg n) := by dsimp [c]; ring
    _ ≤ c * ((1 + δ) * (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (hS m (by omega)) hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Cube.Slotnet59
