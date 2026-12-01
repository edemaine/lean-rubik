module

public import Rubik.Slotnet61DepthSelection
public import Rubik.Slotnet61EmitTime
public import Rubik.Slotnet61BlockRecords
public import Rubik.Slotnet61WeightTable
import Mathlib.Tactic

/-! Sum the instruction budgets of the checked RAM steps over the
geometry used in the move bound. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 IntegerScores

def depthSelectionTime {m : ℕ} (blocks : List (SelectionBlock m)) : ℕ :=
  20 * trialTerms blocks + scanAndCommitTime blocks + 3 * m

theorem gridDepthSelectionTime_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) :
    depthSelectionTime (gridSelection u W D) ≤
      (1122 * letters ^ 2 + 11 * letters + 11) * m ^ 2 := by
  have hm : m ≤ m ^ 2 := by cases m <;> nlinarith
  calc
    _ ≤ 20 * (22 * letters ^ 2 * m ^ 2) + ((682 * letters ^ 2 + 11 * letters + 8) * m ^ 2) +
          3 * m ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (gridTrialTerms_le hu D scramble))
        (gridScanAndCommitTime_le hu D scramble)) (Nat.mul_le_mul_left _ hm)
    _ = _ := by ring

theorem scoreWidth_le (m : ℕ) :
    scoreWordWidth m (integerWidthUnit (m + 1)) ≤ 3727 * ((m + 1).log2 + 1) := by
  have hu := integerWidthUnit_le (m + 1)
  unfold scoreWordWidth
  omega

open Cslib.Algorithms.WordRAM in
def stripRecordTime (m u : ℕ) (i : Fin 61) (rows : ℕ) : ℕ :=
  stripSortTime m u i rows +
    ((10 * rows + 27 * (rows / substripWidth i u + 1)) * m + 5 * (rows / substripWidth i u + 1))

def gridRecordTime {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : ℕ :=
  ∑ i : Fin 61, ((partitionStrips D W).map fun p => stripRecordTime m u i p.1.length).sum

private theorem record_list_le (m u : ℕ) (i : Fin 61) (rows : List ℕ)
    (hrows : rows.sum ≤ m) (hn : rows.length ≤ m + 1) :
    (rows.map (stripRecordTime m u i)).sum ≤
      (rows.map (stripSortTime m u i)).sum + 74 * (m + 1) ^ 2 := by
  have hbound (r : ℕ) :
      stripRecordTime m u i r ≤ stripSortTime m u i r + (42 * r + 32) * (m + 1) := by
    let k := r / substripWidth i u + 1
    have hk : k ≤ r + 1 := Nat.add_le_add_right (Nat.div_le_self ..) 1
    change _ + ((10 * r + 27 * k) * m + 5 * k) ≤ _
    apply Nat.add_le_add_left
    calc
      _ ≤ (10 * r + 27 * (r + 1)) * (m + 1) + (5 * (r + 1)) * (m + 1) :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 27 hk) _)
          (Nat.le_succ _)) ((Nat.mul_le_mul_left 5 hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      _ = _ := by ring
  calc
    _ ≤ (rows.map fun r => stripSortTime m u i r + (42 * r + 32) * (m + 1)).sum :=
      List.sum_le_sum (fun r _ => hbound r)
    _ = (rows.map (stripSortTime m u i)).sum +
        (42 * rows.sum + 32 * rows.length) * (m + 1) := by
      rw [List.sum_map_add, List.sum_map_mul_right, List.sum_map_add, List.sum_map_mul_left]
      have he : (rows.map (fun _ => (32 : ℕ))).sum = 32 * rows.length := by simp [Nat.mul_comm]
      rw [he, show (fun b : ℕ => b) = id from rfl, List.map_id]
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ (42 * (m + 1) + 32 * (m + 1)) * (m + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ (hrows.trans (Nat.le_succ _)))
            (Nat.mul_le_mul_left _ hn))
        _ = _ := by ring

private theorem record_time_sums_le (m u : ℕ) (rows : List ℕ)
    (hs : rows.sum ≤ m) (hl : rows.length ≤ m + 1) :
    (∑ i : Fin 61, (rows.map (stripRecordTime m u i)).sum) ≤
      (∑ i : Fin 61, (rows.map (stripSortTime m u i)).sum) + 4514 * (m + 1) ^ 2 := by
  calc
    _ ≤ ∑ i : Fin 61, ((rows.map (stripSortTime m u i)).sum + 74 * (m + 1) ^ 2) :=
      Finset.sum_le_sum (fun i _ => record_list_le m u i rows hs hl)
    _ = _ := by
      have hk : (∑ _ : Fin 61, 74 * (m + 1) ^ 2) = 4514 * (m + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [Finset.sum_add_distrib, hk]

/-- The record budget includes gathering the masks and compacting the sorted
columns. The row count and the number of sub-strips bound these two passes. -/
theorem gridRecordTime_le {m u W : ℕ} (D : Finset (Fin m)) :
    gridRecordTime u W D ≤ gridSortTime u W D + 4514 * (m + 1) ^ 2 := by
  let P := partitionStrips D W
  have hrows : (P.map fun p => p.1.length).sum ≤ m :=
    (partition_row_count D).trans_le ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hp : (P.map fun p => p.1.length).length ≤ m + 1 := by
    simpa only [P, partitionStrips, List.length_map, List.length_range] using
      Nat.add_le_add_right (Nat.div_le_self m W) 1
  have h := record_time_sums_le m u (P.map fun p => p.1.length) hrows hp
  simpa only [gridRecordTime, gridSortTime, List.map_map, Function.comp_def, P] using h

open Filter in
theorem gridRecordTime_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ D : Finset (Fin m),
      let u := integerWidthUnit (m + 1)
      gridRecordTime u ((176 * u) ^ 2) D ≤ 452315 * (m + 1) ^ 2 := by
  filter_upwards [gridSortTime_eventually] with m hm D
  have h := gridRecordTime_le (u := integerWidthUnit (m + 1)) (W := (176 * integerWidthUnit (m + 1)) ^ 2) D
  exact (h.trans (Nat.add_le_add_right (hm D) _)).trans_eq (by ring)

end Rubik.Cube.Slotnet61
