module

public import Rubik.Slotnet61RunGroups
public import Rubik.Slotnet61SortTime
import Mathlib.Tactic

/-! Charge grouped emission over all sub-strips. There are at most as many
runs as columns, so the runtime does not depend on the rarity bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 StripEmission

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem switchWidthCheck :
    physicalStages.all (fun t => decide (t.switch.length ≤ 16)) = true := by
  decide +kernel

theorem RunEmission.stage_budget_le (i : Fin 61) (before : ℕ) (l : StripTurnsRAM.Layout)
    (keys : List ℕ) :
    StripTurnsRAM.budget l (RunEmission.runTemplate (SlotnetColumnFrame.framedStage (stageAt i) before))
      (runs l.cols keys) ≤ (951 + 520 * l.height) * keys.length + 2 := by
  apply StripTurnsRAM.budget_le
  have h : (stageAt i).switch.length ≤ 16 :=
    of_decide_eq_true (List.all_eq_true.mp switchWidthCheck _ (stageAt_mem i))
  simp only [RunEmission.runTemplate, List.length_append, List.length_singleton, undo_length,
    SlotnetColumnFrame.framedStage]
  omega

def stripEmitTime {m : ℕ} (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1))) : ℕ :=
  ((RowChunks.chunks (substripWidth i u) rows).map fun b =>
    (951 + 520 * b.length) * cols.length + 2).sum

def gridEmitTime {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : ℕ :=
  ∑ i : Fin 61, ((partitionStrips D W).map fun p => stripEmitTime i u p.1 p.2).sum

private theorem stripEmitTime_le {m u : ℕ} (hu : 0 < u) (i : Fin 61)
    (rows cols : List (Fin (m + 1))) (hc : cols.length ≤ m + 1) :
    stripEmitTime i u rows cols ≤ (rows.length + 1) * (953 * (m + 1)) +
      rows.length * (520 * (m + 1)) := by
  let bs := RowChunks.chunks (substripWidth i u) rows
  have h (xs : List (List (Fin (m + 1)))) :
      (xs.map fun b => (951 + 520 * b.length) * cols.length + 2).sum =
        xs.length * (951 * cols.length + 2) + xs.flatten.length * (520 * cols.length) := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.length_append, ih]
      ring
  rw [stripEmitTime, h, RowChunks.chunks_flatten _ (substripWidth_pos i hu), RowChunks.chunks_length]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.div_le_self ..) 1) (by omega)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

theorem gridEmitTime_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    gridEmitTime u W D ≤ 147986 * (m + 1) ^ 2 := by
  let P := partitionStrips D W
  have hrows : (P.map fun p => p.1.length).sum ≤ m :=
    (partition_row_count D).trans_le ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hcount : P.length ≤ m + 1 := by
    simpa only [P, partitionStrips, List.length_map, List.length_range] using
      Nat.add_le_add_right (Nat.div_le_self m W) 1
  have hcol (p : List (Fin (m + 1)) × List (Fin (m + 1))) (hp : p ∈ P) : p.2.length ≤ m + 1 := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    simp only [depthList, List.length_map, Finset.length_sort]
    exact (Finset.card_le_univ _).trans (by simp)
  have hin (xs : List (List (Fin (m + 1)) × List (Fin (m + 1)))) :
      (xs.map (fun p => (p.1.length + 1) * (953 * (m + 1)) + p.1.length * (520 * (m + 1)))).sum =
        ((xs.map fun p => p.1.length).sum + xs.length) * (953 * (m + 1)) +
        (xs.map fun p => p.1.length).sum * (520 * (m + 1)) := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring
  have hstage (i : Fin 61) :
      (P.map fun p => stripEmitTime i u p.1 p.2).sum ≤ 2426 * (m + 1) ^ 2 := by
    calc
      _ ≤ (P.map (fun p => (p.1.length + 1) * (953 * (m + 1)) +
          p.1.length * (520 * (m + 1)))).sum :=
        List.sum_le_sum (fun p hp => stripEmitTime_le hu i _ _ (hcol p hp))
      _ ≤ (2 * (m + 1)) * (953 * (m + 1)) + (m + 1) * (520 * (m + 1)) := by
        rw [hin]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  exact (Finset.sum_le_sum (fun i _ => hstage i)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    ring)

end Rubik.Cube.Slotnet61
