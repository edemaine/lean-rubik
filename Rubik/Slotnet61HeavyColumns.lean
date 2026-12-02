module

public import Rubik.Slotnet61Execution
public import Rubik.Slotnet61SampleRates
public import Rubik.SparseRowConcentration
import Mathlib.Tactic

/-! Bound a column's chance of exceeding the allowed number of switched rows. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset SparseRowPatterns

private theorem card_columnSetting {m : ℕ} (rows : List (Fin (m + 1))) (hr : rows.Nodup)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (col : Fin (m + 1)) :
    (OneTurnStage.columnSetting rows choice col).card =
      (univ.filter fun r : Fin rows.length => choice col (rows.get r)).card := by
  symm
  apply Finset.card_bij (fun i _ => rows.get i)
  · intro i hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _), (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact hr.get_inj_iff.mp hij
  · intro r hr'
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_filter.mp hr').1)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr').2⟩, rfl⟩

/-- Transfer a uniform coloring event bound to the overweight rate of a sampled column. -/
theorem heavy_event_column_rate_of {m k : ℕ} {tilt : ℝ} (testColor : BalancedColoring → Bool) (p ρ : ℝ)
    (hrate : ((univ.filter fun q : BalancedColoring => testColor q).card : ℝ) ≤
      p * Fintype.card BalancedColoring)
    (scramble : List (Move m)) (rows : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (col : Fin m) (hcol : col.succ ∉ rows)
    (htilt : 1 ≤ tilt) (htail : (1 + (tilt - 1) * p) ^ rows.length / tilt ^ k ≤ ρ) :
    ((univ.filter fun pick : Fin m → EvenWires => k <
      (OneTurnStage.columnSetting rows
        (fun c r => testColor (reachableColoring c r (scramble ++ sampleRows pick)))
        col.succ).card).card : ℝ) ≤ ρ * Fintype.card (Fin m → EvenWires) := by
  classical
  let getRow (i : Fin rows.length) : Fin m := (rows.get i).pred (fun h => hr0 (h ▸ List.get_mem _ _))
  have hsucc (i : Fin rows.length) : (getRow i).succ = rows.get i := Fin.succ_pred _ _
  let embed : Fin rows.length ↪ Fin m := ⟨getRow, fun i j h =>
    hr.get_inj_iff.mp ((hsucc i).symm.trans ((congrArg Fin.succ h).trans (hsucc j)))⟩
  have hout : col ∉ Set.range embed := by
    rintro ⟨i, hi⟩
    exact hcol ((congrArg Fin.succ hi) ▸ ((hsucc i).symm ▸ List.get_mem _ _))
  have hne (i : Fin rows.length) : getRow i ≠ col := fun h => hout ⟨i, h⟩
  have hselect (fixed : EvenWires) (i : Fin rows.length) :=
    test_given_column testColor p hrate (getRow i) col (hne i) (execute scramble solved)
      (reachableColoring col.succ (getRow i).succ scramble) rfl fixed
  choose test htest happly using hselect
  have hbit (pick : Fin m → EvenWires) (i : Fin rows.length) :
      testColor (reachableColoring col.succ (rows.get i) (scramble ++ sampleRows pick)) =
        test (pick col) i (pick (embed i)) := by
    rw [← hsucc i]
    apply happly (pick col) i pick rfl
    change faceIndex ∘ orbitColor col.succ (getRow i).succ
        (execute (scramble ++ sampleRows pick) solved) = _
    have hcat : execute (scramble ++ sampleRows pick) solved =
        execute (sampleRows pick) (execute scramble solved) := by
      unfold execute
      rw [eval_append]
      rfl
    rw [hcat]
  have hsetting (pick : Fin m → EvenWires) :
      (OneTurnStage.columnSetting rows (fun c r => testColor (reachableColoring c r (scramble ++ sampleRows pick)))
        col.succ).card = rowWeight (test (pick col)) (pick ∘ embed) := by
    rw [card_columnSetting _ hr]
    unfold rowWeight
    simp_rw [hbit, Function.comp_apply]
  simp_rw [hsetting]
  apply (div_le_iff₀ (by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin m → EvenWires)))).mp
  exact (proportion_heavy_rows_le embed col hout test _ _ _ htilt htest).trans htail

theorem heavy_event_column_rate {m k : ℕ} (testColor : BalancedColoring → Bool) (p ρ : ℝ)
    (hrate : ((univ.filter fun q : BalancedColoring => testColor q).card : ℝ) ≤
      p * Fintype.card BalancedColoring)
    (scramble : List (Move m)) (rows : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (col : Fin m) (hcol : col.succ ∉ rows)
    (htail : (1 + (257 / 256 - 1) * p) ^ rows.length / (257 / 256 : ℝ) ^ k ≤ ρ) :
    ((univ.filter fun pick : Fin m → EvenWires => k <
      (OneTurnStage.columnSetting rows
        (fun c r => testColor (reachableColoring c r (scramble ++ sampleRows pick)))
        col.succ).card).card : ℝ) ≤ ρ * Fintype.card (Fin m → EvenWires) :=
  heavy_event_column_rate_of testColor p ρ hrate scramble rows hr hr0 col hcol (by norm_num) htail

theorem heavy_column_rate {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (hlen : rows.length ≤ substripWidth stage u) (col : Fin m) (hcol : col.succ ∉ rows) :
    ((univ.filter fun pick : Fin m → EvenWires => substripLimit stage u <
      (OneTurnStage.columnSetting rows (choicesFor (scramble ++ sampleRows pick) (stageAt stage))
        col.succ).card).card : ℝ) ≤
      (4095 / 4096 : ℝ) ^ u * Fintype.card (Fin m → EvenWires) := by
  classical
  by_cases hs : stage ∈ sparseStageList
  · have h := heavy_event_column_rate (k := substripLimit stage u) (rareBit stage) (rareRate stage)
      ((4095 / 4096 : ℝ) ^ u) (rareBit_rate stage) scramble rows hr hr0 col hcol (by
        simpa only [show (257 / 256 - 1 : ℝ) = 1 / 256 by norm_num, div_eq_mul_inv, one_mul,
          mul_comm (256 : ℝ)⁻¹] using rarity_decay stage u rows.length hlen)
    have hchoice (pick : Fin m → EvenWires) :
        choicesFor (scramble ++ sampleRows pick) (stageAt stage) =
          fun c r => rareBit stage (reachableColoring c r (scramble ++ sampleRows pick)) := by
      funext c r
      exact routeBit_rare _ _ hs
    simp_rw [hchoice]
    exact h
  · have hlimit := dense_width_eq_limit stage u hs
    have hn (pick : Fin m → EvenWires) :
        (OneTurnStage.columnSetting rows (choicesFor (scramble ++ sampleRows pick) (stageAt stage))
          col.succ).card ≤ substripLimit stage u := by
      rw [← hlimit]
      exact (card_le_card (filter_subset _ _)).trans ((List.toFinset_card_le (l := rows)).trans hlen)
    have hempty : (univ.filter fun pick : Fin m → EvenWires => substripLimit stage u <
        (OneTurnStage.columnSetting rows (choicesFor (scramble ++ sampleRows pick) (stageAt stage))
          col.succ).card) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun pick hp => (not_lt_of_ge (hn pick)) (mem_filter.mp hp).2
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

end Rubik.Cube.Slotnet61
