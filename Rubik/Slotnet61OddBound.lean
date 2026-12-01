module

public import Rubik.Slotnet61EvenBound
public import Rubik.Slotnet61DepthSupport
public import Rubik.Slotnet61SampleOddRows
public import Rubik.Slotnet59Odd
import Mathlib.Tactic

/-! Solve the ordinary center orbits of a padded odd cube after the
exceptional-piece solve and the exceptional-preserving row randomizer. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Filter Finset Slotnet59
open scoped Topology

private theorem odd_execute_append {m : ℕ} (a b : List (Odd.Move m)) (q : Odd.State m) :
    Odd.execute (a ++ b) q = Odd.execute b (Odd.execute a q) := by
  unfold Odd.execute
  rw [eval_append]
  rfl

theorem solve_odd {m u W : ℕ} (hm : 0 < m) (hu : 0 < u) (hW : 0 < W)
    (scramble : List (Odd.Move m)) :
    ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
      (word.length : ℝ) ≤ gridBudget (m + 1) u W +
        ((Odd.exceptionalConstant : ℝ) + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * W := by
  obtain ⟨pre, hpre, hpreSolve⟩ := Odd.exceptional_preprocess scramble
  let original := (scramble ++ pre).flatMap Odd.expandMove
  let D := (univ : Finset (Fin (m + 1))).erase (Fin.last m)
  let a := greedyGridRows u W D original
  have hcost := greedyGridRows_budget hu hW D original
  let probe := original ++ sampleRows a
  let sampled := sampleOddRows a
  let paddedScramble := original ++ sampled.flatMap Odd.expandMove
  let prepared := Odd.execute (pre ++ sampled) (Odd.execute scramble Odd.solved)
  let padded := prepared ∘ Odd.collapseSticker
  let main := compileGrid u W D (choicesFor probe)
  let pairs := (sameStripPairs (m + 1) W).filter fun p => p.1 ∈ D ∧ p.2 ∈ D
  have hm' : 2 ≤ m + 1 := by omega
  have hcat (a b : List (Move (m + 1))) (q : State (m + 1)) :
      execute (a ++ b) q = execute b (execute a q) :=
    (centerGrid (m + 1) faceIndex).execute_append a b q
  have hreach : execute paddedScramble solved = padded := by
    change execute paddedScramble (Odd.solved ∘ Odd.collapseSticker) = padded
    have he : paddedScramble = (scramble ++ (pre ++ sampled)).flatMap Odd.expandMove := by
      simp only [paddedScramble, original, List.flatMap_append, List.append_assoc]
    rw [he, Odd.execute_expandWord, odd_execute_append]
  have hpadded (p : Sticker (m + 1))
      (h : ∃ i : Fin (m + 1), DepthsIn (fun x =>
        x = 0 ∨ x = i.succ ∨ x = Fin.last (m + 1)) p) :
      padded p = solved p := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd, hp⟩ := Odd.collapse_local_at hm i p hi
    have hfix := sampleOddRows_fixes a d hd (Odd.collapseSticker p) hp
    have hsym := (Equiv.symm_apply_eq _).mpr hfix.symm
    change Odd.execute (pre ++ sampled) (Odd.execute scramble Odd.solved) (Odd.collapseSticker p) = _
    rw [odd_execute_append]
    change Odd.execute pre (Odd.execute scramble Odd.solved)
      ((eval Odd.permutation sampled).symm (Odd.collapseSticker p)) = _
    rw [hsym]
    exact hpreSolve d _ hd hp
  have hpairs (p : Fin (m + 1) × Fin (m + 1)) (hp : p ∈ pairs) : p.1 ≠ p.2 :=
    (mem_offDiag.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.2
  have hready (i j : Fin (m + 1)) (hij : i ≠ j) (hout : (i, j) ∉ pairs) :
      orbitColor i.succ j.succ (execute main (execute paddedScramble solved)) =
        orbitColor i.succ j.succ solved := by
    have h := compileGrid_cell hm' hu W D (choicesFor probe) (execute paddedScramble solved) j i hij.symm
    by_cases hin : i ∈ D ∧ j ∈ D
    · have hdiff : j.val / W ≠ i.val / W := fun h =>
        hout (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩, h.symm⟩, hin⟩)
      have hcolor : orbitColor i.succ j.succ (execute paddedScramble solved) =
          orbitColor i.succ j.succ (execute probe solved) := by
        unfold paddedScramble probe
        rw [hcat, hcat]
        exact sampleOddRows_color a j i (mem_erase.mp hin.2).1 (mem_erase.mp hin.1).1 hij.symm _
      have hr := compileGrid_cell hm' hu W D (choicesFor probe) (execute probe solved) j i hij.symm
      rw [hcolor] at h
      have hsort := compileGrid_sorts hm' hu W D probe j i hin.2 hin.1 hdiff
      funext k
      exact (faceIndex_injective (congrFun (h.trans hr.symm) k)).trans (congrFun hsort k)
    · rw [ite_eq_right (fun hh => hin ⟨hh.2.1, hh.1⟩), hreach] at h
      rw [hreach]
      funext k
      refine (faceIndex_injective (congrFun h k)).trans ?_
      apply hpadded
      have hlast : i = Fin.last m ∨ j = Fin.last m := by
        by_contra hn
        have hi : i ≠ Fin.last m := fun h => hn (.inl h)
        have hj : j ≠ Fin.last m := fun h => hn (.inr h)
        exact hin ⟨by simpa [D] using hi, by simpa [D] using hj⟩
      rcases hlast with rfl | rfl
      · exact ⟨j, fun ax => (Odd.speffz_depths (Fin.last m).succ j.succ k ax).imp_right Or.symm⟩
      · exact ⟨i, Odd.speffz_depths i.succ (Fin.last m).succ k⟩
  have hex (i : Fin (m + 1)) (p : Sticker (m + 1)) (hi : OneDepth i.succ p) :
      execute main (execute paddedScramble solved) p = solved p := by
    rw [hreach, execute_of_fixed _ _ _ (compileGrid_fixes_oneDepth hm' hu W D _ i p hi)]
    exact hpadded p ⟨i, fun ax => (hi ax).imp_right Or.inl⟩
  let ordinaryMove (v : Move (m + 1)) := v.2.1.1 ≠ Fin.last (m + 1)
  obtain ⟨repair, hsolve, hrepair, hrepairMoves⟩ :=
    finish_orbits_with (by omega) paddedScramble main ordinaryMove pairs hpairs hex hready (by
      intro p hp
      have hD := (mem_filter.mp hp).2
      obtain ⟨w, hl, ha, hf, hs⟩ := greedy_center_orbit_supported (Fin.succ_ne_zero _)
        (Fin.succ_ne_zero _) (fun he => hpairs p hp (Fin.succ_injective _ he)) (paddedScramble ++ main)
      refine ⟨w, hl, ha, hf, fun v hv => ?_⟩
      change v.2.1.1 ≠ Fin.last (m + 1)
      rcases hs v hv with he | he | he
      · rw [he]
        simpa only [Fin.castSucc_zero] using Fin.castSucc_ne_last (0 : Fin (m + 1))
      · intro h
        exact (mem_erase.mp hD.1).1 (Fin.succ_injective _ (he.symm.trans h))
      · intro h
        exact (mem_erase.mp hD.2).1 (Fin.succ_injective _ (he.symm.trans h)))
  let ordinary := main ++ repair
  have hmainMoves : ∀ v ∈ main, ordinaryMove v :=
    compileGrid_avoids u W D (choicesFor probe) (Fin.last m) (notMem_erase _ _)
  have hwords : ∀ v ∈ ordinary, ordinaryMove v :=
    fun v hv => (List.mem_append.mp hv).elim (hmainMoves v) (hrepairMoves v)
  let suffix := ordinary.map Odd.collapseMove
  have hexpand : suffix.flatMap Odd.expandMove = ordinary := Odd.expand_collapse_word _ hwords
  refine ⟨(pre ++ sampled) ++ suffix, ?_, ?_⟩
  · rw [odd_execute_append]
    change Odd.execute suffix prepared = Odd.solved
    funext p
    obtain ⟨s, rfl⟩ := Odd.collapseSticker_surjective m p
    have he := congrFun (Odd.execute_expandWord suffix prepared) s
    rw [hexpand] at he
    change execute ordinary padded s = Odd.execute suffix prepared (Odd.collapseSticker s) at he
    rw [← he, ← hreach]
    exact congrFun hsolve s
  · have hmain : (main.length : ℝ) ≤ gridBudget (m + 1) u W :=
      (le_add_of_nonneg_left (show 0 ≤ ((sampleRows a).length : ℝ) by positivity)).trans hcost
    have hsample : (sampled.length : ℝ) ≤ m * oddSampleWordBound := by
      exact_mod_cast sampleOddRows_length_le a
    have hlin : (pre.length : ℝ) + sampled.length ≤
        ((Odd.exceptionalConstant : ℝ) + oddSampleWordBound) * (m + 2) := by
      have hpre' : (pre.length : ℝ) ≤ (Odd.exceptionalConstant : ℝ) * (m + 2) := by exact_mod_cast hpre
      have hs : (m : ℝ) * oddSampleWordBound ≤ (m + 2) * oddSampleWordBound := by
        gcongr
        linarith
      calc
        _ ≤ (Odd.exceptionalConstant : ℝ) * (m + 2) + (m + 2) * oddSampleWordBound :=
          add_le_add hpre' (hsample.trans hs)
        _ = _ := by ring
    have hpcount : pairs.card ≤ (m + 1) * W :=
      (Finset.card_filter_le _ _).trans (sameStripPairs_card _ _ hW)
    have hrep : (repair.length : ℝ) ≤ 144 * (m + 1) * W := by
      have hh := hrepair.trans (Nat.mul_le_mul_left 144 hpcount)
      exact_mod_cast (show repair.length ≤ 144 * (m + 1) * W by simpa only [Nat.mul_assoc] using hh)
    simp only [List.length_append, suffix, ordinary, List.length_map, Nat.cast_add]
    linarith only [hlin, hmain, hrep]

/-- The unconditional bound for reachable odd cubes. -/
theorem odd_cube_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let K : ℝ := (Odd.exceptionalConstant : ℝ) + oddSampleWordBound
  let c : ℝ := 13884 / 1000 + ε / 2
  let δ : ℝ := (ε / 2) / c
  have hc : 0 < c := by unfold c; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) (ε / 2) (by positivity)),
    (widthUnit_tendsto.comp hx).eventually_gt_atTop 0,
    padding_negligible δ hδ, eventually_gt_atTop (0 : ℕ)] with m hbudget hu hpadding hm
  intro scramble
  let x : ℝ := (m : ℝ) + 2
  have hu' : 0 < widthUnit x := hu
  have hW : 0 < superWidth x := by unfold superWidth denseWidth; positivity
  obtain ⟨word, hsolve, hlen⟩ := solve_odd hm hu' hW scramble
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
  have hj := gridBudget_le_real hm' K
  push_cast at hj
  have hlen' : (word.length : ℝ) ≤ realGridBudget (K + sampleWordBound) x := hlen.trans hj
  let n : ℝ := 2 * ((m : ℝ) + 1) + 1
  have hfactor : c * (1 + δ) = 13884 / 1000 + ε := by
    change c * (1 + (ε / 2) / c) = _
    rw [mul_add, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
    unfold c
    ring
  refine ⟨word, hsolve, ?_⟩
  calc
    _ ≤ c * (2 * x) ^ 2 / lg (2 * x) := hlen'.trans hbudget
    _ ≤ c * ((1 + δ) * n ^ 2 / lg n) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpadding hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Cube.Slotnet61
