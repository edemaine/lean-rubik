module

public import Rubik.Slotnet61OddBound
public import Rubik.Slotnet61LookaheadBudget
import Mathlib.Tactic

/-! Transfer certified lookahead frequencies to whole-cube slice-turn bounds. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Filter Finset Slotnet59
open scoped Topology

set_option linter.concreteInstances false

section

variable [BlockBudget]

theorem solve_even {m u W : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hm : 2 ≤ m) (hu : 0 < u) (hW : 0 < W)
    (scramble : List (Move m)) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      (word.length : ℝ) ≤ gridBudget m u W + (exceptionalConstant : ℝ) * (m + 1) + 144 * m * W := by
  obtain ⟨pre, hpre, hpreSolve⟩ := exceptional_preprocess scramble
  obtain ⟨a, ha⟩ := exists_grid_budget rates hu hW (univ : Finset (Fin m)) (scramble ++ pre)
  let main := emitGrid u W (univ : Finset (Fin m))
    (choicesFor policy (scramble ++ pre ++ sampleRows a))
  let prefixWord := pre ++ sampleRows a ++ main
  let pairs := sameStripPairs m W
  have hcat (v w : List (Move m)) (q : State m) : execute (v ++ w) q = execute w (execute v q) :=
    (centerGrid m faceIndex).execute_append v w q
  have hex (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
      execute prefixWord (execute scramble solved) s = solved s := by
    dsimp only [prefixWord]
    rw [hcat, hcat,
      execute_of_fixed _ _ _ (emitGrid_fixes_oneDepth hm hu W univ _ i s hs),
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
    exact emitGrid_sorts policy hm hu W univ (scramble ++ pre ++ sampleRows a) j i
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

noncomputable def realGridBudget (linear x : ℝ) : ℝ :=
  realGridBudgetFor BlockBudget.bits (72057594037927935 / 72057594037927936) (widthScore : ℝ) linear x

theorem realGridBudget_eventually (linear target : ℝ) (ht : (widthScore : ℝ) / 4 < target) :
    ∀ᶠ x : ℝ in atTop, realGridBudget linear x ≤
      target * (2 * x) ^ 2 / lg (2 * x) := by
  have hh := (tendsto_order.mp (realGridBudgetFor_normalized_tendsto
    (b := BlockBudget.bits) (ρ := 72057594037927935 / 72057594037927936) BlockBudget.bits_pos (by norm_num) (by norm_num)
    (widthScore : ℝ) linear)).2
    target ht
  filter_upwards [hh, eventually_gt_atTop (1 : ℝ)] with x hb hx
  have hlog : 0 < lg (2 * x) := Real.logb_pos (by norm_num) (by linarith)
  have hx' : 0 < (2 * x) ^ 2 := by positivity
  apply (le_div_iff₀ hlog).mpr
  exact (div_le_iff₀ hx').mp hb.le

theorem gridBudget_le_real {m : ℕ} {x : ℝ} (hmx : (m : ℝ) ≤ x) (K : ℝ) :
    gridBudget m (widthUnitFor BlockBudget.bits x) (superWidth x) + K * x + 144 * m * superWidth x ≤
      realGridBudget (K + sampleWordBound) x :=
  gridBudgetFor_le_real hmx K (widthScore : ℝ) widthScore_nonneg (by norm_num)

/-- The even-cube bound obtained from the local frequency certificate. -/
theorem even_cube_upper_of_rates_for {target : ℝ} (ht : (widthScore : ℝ) / 4 < target)
    {policy : RoutingPolicy} (rates : CertifiedRates policy) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (target + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  let K : ℝ := (exceptionalConstant : ℝ) + sampleWordBound
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (realGridBudget_eventually K (target + ε) (by linarith)),
    ((widthUnitFor_tendsto (b := BlockBudget.bits) BlockBudget.bits_pos).comp hx).eventually_gt_atTop 0,
    (widthUnit_tendsto.comp hx).eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℕ)] with m hbudget hu hbase hm
  intro scramble
  let x : ℝ := (m : ℝ) + 1
  have hu' : 0 < widthUnitFor BlockBudget.bits x := hu
  have hW : 0 < superWidth x := pow_pos (Nat.mul_pos (by decide) hbase) _
  obtain ⟨word, hsolve, hlen⟩ := solve_even rates hm hu' hW scramble
  have hmx : (m : ℝ) ≤ x := by dsimp [x]; linarith
  exact ⟨word, hsolve, hlen.trans ((gridBudget_le_real hmx exceptionalConstant).trans hbudget)⟩

omit [BlockBudget] in
private theorem odd_execute_append {m : ℕ} (a b : List (Odd.Move m)) (q : Odd.State m) :
    Odd.execute (a ++ b) q = Odd.execute b (Odd.execute a q) := by
  unfold Odd.execute
  rw [eval_append]
  rfl

theorem solve_odd {m u W : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hm : 0 < m) (hu : 0 < u) (hW : 0 < W)
    (scramble : List (Odd.Move m)) :
    ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
      (word.length : ℝ) ≤ gridBudget (m + 1) u W +
        ((Odd.exceptionalConstant : ℝ) + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * W := by
  obtain ⟨pre, hpre, hpreSolve⟩ := Odd.exceptional_preprocess scramble
  let original := (scramble ++ pre).flatMap Odd.expandMove
  let D := (univ : Finset (Fin (m + 1))).erase (Fin.last m)
  obtain ⟨a, hcost⟩ := exists_grid_budget rates hu hW D original
  let probe := original ++ sampleRows a
  let sampled := sampleOddRows a
  let paddedScramble := original ++ sampled.flatMap Odd.expandMove
  let prepared := Odd.execute (pre ++ sampled) (Odd.execute scramble Odd.solved)
  let padded := prepared ∘ Odd.collapseSticker
  let main := emitGrid u W D (choicesFor policy probe)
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
    have h := emitGrid_cell hm' hu W D (choicesFor policy probe) (execute paddedScramble solved) j i hij.symm
    by_cases hin : i ∈ D ∧ j ∈ D
    · have hdiff : j.val / W ≠ i.val / W := fun h =>
        hout (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩, h.symm⟩, hin⟩)
      have hcolor : orbitColor i.succ j.succ (execute paddedScramble solved) =
          orbitColor i.succ j.succ (execute probe solved) := by
        unfold paddedScramble probe
        rw [hcat, hcat]
        exact sampleOddRows_color a j i (mem_erase.mp hin.2).1 (mem_erase.mp hin.1).1 hij.symm _
      have hr := emitGrid_cell hm' hu W D (choicesFor policy probe) (execute probe solved) j i hij.symm
      rw [hcolor] at h
      have hsort := emitGrid_sorts policy hm' hu W D probe j i hin.2 hin.1 hdiff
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
    rw [hreach, execute_of_fixed _ _ _ (emitGrid_fixes_oneDepth hm' hu W D _ i p hi)]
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
    emitGrid_avoids u W D (choicesFor policy probe) (Fin.last m) (notMem_erase _ _)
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

/-- The odd-cube bound obtained from the local frequency certificate. -/
theorem odd_cube_upper_of_rates_for {target : ℝ} (ht : (widthScore : ℝ) / 4 < target)
    {policy : RoutingPolicy} (rates : CertifiedRates policy) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (target + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let K : ℝ := (Odd.exceptionalConstant : ℝ) + oddSampleWordBound
  let c : ℝ := target + ε / 2
  let δ : ℝ := (ε / 2) / c
  have hc : 0 < c := by have := widthScore_nonneg; unfold c; linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) c (by dsimp [c]; linarith)),
    ((widthUnitFor_tendsto (b := BlockBudget.bits) BlockBudget.bits_pos).comp hx).eventually_gt_atTop 0,
    (widthUnit_tendsto.comp hx).eventually_gt_atTop 0,
    padding_negligible δ hδ, eventually_gt_atTop (0 : ℕ)] with m hbudget hu hbase hpadding hm
  intro scramble
  let x : ℝ := (m : ℝ) + 2
  have hu' : 0 < widthUnitFor BlockBudget.bits x := hu
  have hW : 0 < superWidth x := pow_pos (Nat.mul_pos (by decide) hbase) _
  obtain ⟨word, hsolve, hlen⟩ := solve_odd rates hm hu' hW scramble
  have hm' : ((m + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
  have hj := gridBudget_le_real hm' K
  push_cast at hj
  have hlen' : (word.length : ℝ) ≤ realGridBudget (K + sampleWordBound) x := hlen.trans hj
  let n : ℝ := 2 * ((m : ℝ) + 1) + 1
  have hfactor : c * (1 + δ) = target + ε := by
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

end

theorem even_cube_upper_of_rates {policy : RoutingPolicy} (rates : CertifiedRates policy) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  even_cube_upper_of_rates_for stage_width_coefficient rates ε hε

theorem odd_cube_upper_of_rates {policy : RoutingPolicy} (rates : CertifiedRates policy) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m), Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (1363744 / 100000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  odd_cube_upper_of_rates_for stage_width_coefficient rates ε hε

end Rubik.Cube.Slotnet61.Lookahead
