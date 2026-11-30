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

theorem heavy_column_rate {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (hlen : rows.length ≤ substripWidth stage u) (col : Fin m) (hcol : col.succ ∉ rows) :
    ((univ.filter fun pick : Fin m → EvenWires => substripLimit stage u <
      (OneTurnStage.columnSetting rows (choicesFor (scramble ++ sampleRows pick) (stageAt stage))
        col.succ).card).card : ℝ) ≤
      (15 / 16 : ℝ) ^ u * Fintype.card (Fin m → EvenWires) := by
  classical
  by_cases hs : stage = 0 ∨ stage = 1 ∨ stage = 31
  · let getRow (i : Fin rows.length) : Fin m := (rows.get i).pred (fun h => hr0 (h ▸ List.get_mem _ _))
    have hsucc (i : Fin rows.length) : (getRow i).succ = rows.get i := Fin.succ_pred _ _
    let embed : Fin rows.length ↪ Fin m := ⟨getRow, fun i j h =>
      hr.get_inj_iff.mp ((hsucc i).symm.trans ((congrArg Fin.succ h).trans (hsucc j)))⟩
    have hout : col ∉ Set.range embed := by
      rintro ⟨i, hi⟩
      exact hcol ((congrArg Fin.succ hi) ▸ ((hsucc i).symm ▸ List.get_mem _ _))
    have hne (i : Fin rows.length) : getRow i ≠ col := fun h => hout ⟨i, h⟩
    have hselect (fixed : EvenWires) (i : Fin rows.length) :=
      rareBit_given_column stage (getRow i) col (hne i) (execute scramble solved)
        (reachableColoring col.succ (getRow i).succ scramble) rfl fixed
    choose test htest happly using hselect
    have hbit (pick : Fin m → EvenWires) (i : Fin rows.length) :
        choicesFor (scramble ++ sampleRows pick) (stageAt stage) col.succ (rows.get i) =
          test (pick col) i (pick (embed i)) := by
      rw [← hsucc i]
      unfold choicesFor
      rw [routeBit_rare _ _ hs]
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
        (OneTurnStage.columnSetting rows (choicesFor (scramble ++ sampleRows pick) (stageAt stage))
          col.succ).card = rowWeight (test (pick col)) (pick ∘ embed) := by
      rw [card_columnSetting _ hr]
      unfold rowWeight
      simp_rw [hbit, Function.comp_apply]
    simp_rw [hsetting]
    apply (div_le_iff₀ (by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin m → EvenWires)))).mp
    exact (proportion_heavy_rows_le embed col hout test _ _ _ (by norm_num) htest).trans
      (rarity_decay stage u rows.length hlen)
  · push Not at hs
    have hlimit : substripWidth stage u = substripLimit stage u := by
      simp [substripWidth, substripLimit, hs.1, hs.2.1, hs.2.2]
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
