module

public import Rubik.Slotnet61BlockRecords
public import Rubik.Slotnet61Incidences
import Mathlib.Tactic

/-! Enumerate the events incident to a depth directly from the geometry.
Column incidences use a single entry per outside block, and row incidences
enumerate columns only for the block containing the depth. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Slotnet59

def scanBlock {m : ℕ} (stage : Fin 61) (rows : Finset (Fin m)) (cols : List (Fin m))
    (j : Fin m) (outside : Bool) : List (Entry m) :=
  if j ∈ rows then cols.map fun c => ⟨stage, rows, c⟩
  else if outside then [⟨stage, rows, j⟩] else []

private theorem equal_filter {X : Type*} [DecidableEq X] (xs : List X) (hn : xs.Nodup) (j : X) :
    (xs.filter fun k => decide (k = j)) = if j ∈ xs then [j] else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hno, hnd⟩ := List.nodup_cons.mp hn
    by_cases h : a = j
    · subst a
      simp [ih hnd, hno]
    · simp [ih hnd, h, Ne.symm h]

private theorem scanBlock_eq {m : ℕ} (stage : Fin 61) (rows : Finset (Fin m))
    (cols : List (Fin m)) (j : Fin m) (outside : Bool)
    (hn : cols.Nodup) (he : outside = true ↔ j ∈ cols) :
    scanBlock stage rows cols j outside =
      (cols.map fun c => (⟨stage, rows, c⟩ : Entry m)).filter (·.touched j) := by
  by_cases hr : j ∈ rows
  · simp only [scanBlock, ite_eq_left hr]
    symm
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
    simp [Entry.touched, hr]
  · have ht (c : Fin m) : (⟨stage, rows, c⟩ : Entry m).touched j = decide (c = j) := by
      simp [Entry.touched, hr, eq_comm]
    simp only [scanBlock, ite_eq_right hr, List.filter_map, Function.comp_def, ht]
    rw [equal_filter _ hn]
    by_cases hc : j ∈ cols
    · simp only [he.mpr hc, hc, ite_true, List.map_cons, List.map_nil]
    · have hn' := Bool.eq_false_iff.mpr (fun h => hc (he.mp h))
      simp only [hn', hc, Bool.false_eq_true, ite_false, List.map_nil]

/-- Traverse the blocks in the same order as the selection proof. The
arithmetic test for column membership avoids a search through the columns. -/
def scanDepth {m : ℕ} (d u W : ℕ) (j : Fin m) : List (Entry m) :=
  (List.range (m / W + 1)).flatMap fun k =>
    let rows := depthList (stripRowsWithin (activeDepths m d) W k)
    let cols := BlockRecords.outside m d W k
    let isColumn := decide (j.val < d ∧ j.val / W ≠ k)
    sparseStages.flatMap fun i =>
      ((RowChunks.chunks (substripWidth i u) rows).filter (!·.isEmpty)).flatMap fun b =>
        scanBlock i (innerDepths b).toFinset cols j isColumn

theorem scanDepth_eq {m : ℕ} (d u W : ℕ) (j : Fin m) :
    scanDepth d u W j = adjacent (gridSelection u W (activeDepths m d)) j := by
  simp only [scanDepth, adjacent, entries, gridSelection, partitionStrips, chunkSelection,
    List.flatMap_map, List.flatMap_assoc, List.filter_flatMap]
  apply List.flatMap_congr
  intro k _
  let S := stripRowsWithin (activeDepths m d) W k
  have hcol : innerDepths (depthList (activeDepths m d \ S)) = BlockRecords.outside m d W k := by
    apply List.map_injective_iff.mpr (Fin.succ_injective m)
    rw [map_succ_innerDepths _ (depthList_nonzero (activeDepths m d \ S))]
    exact outside_depths m d W k
  simp only [S] at hcol
  rw [hcol]
  apply List.flatMap_congr
  intro i _
  apply List.flatMap_congr
  intro b _
  apply scanBlock_eq
  · exact (List.nodup_finRange m).filter _
  · simp [BlockRecords.outside]

private theorem innerRows_interval {m start height : ℕ} (hs : start + height ≤ m) :
    (innerDepths (intervalRows hs)).toFinset = Finset.univ.map (rowInterval hs) := by
  rw [intervalRows_eq]
  ext r
  exact List.mem_toFinset.trans ((mem_innerDepths (depthList_nonzero _)).trans (mem_depthList _ _))

/-- Every event has a consecutive row interval, so its cache can be addressed
by the stage, the first row, and the column. -/
theorem entry_interval {m d u W : ℕ} (hd : d ≤ m) (hW : 0 < W) {e : Entry m}
    (he : e ∈ entries (gridSelection u W (activeDepths m d))) :
    ∃ first height, ∃ hf : first + height ≤ m,
      0 < height ∧ e.rows = Finset.univ.map (rowInterval hf) := by
  obtain ⟨b, hb, hentry⟩ := List.mem_flatMap.mp he
  obtain ⟨p, hp, hstrip⟩ := List.mem_flatMap.mp hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, _, hblock⟩ := List.mem_flatMap.mp hstrip
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hblock
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hentry
  have hmem := (List.mem_filter.mp ha).1
  have hne : a ≠ [] := by
    have := (List.mem_filter.mp ha).2
    simpa only [Bool.not_eq_true', List.isEmpty_eq_false_iff] using this
  change a ∈ RowChunks.chunks (substripWidth i u)
    (depthList (stripRowsWithin (activeDepths m d) W k)) at hmem
  rw [strip_interval hd hW] at hmem
  obtain ⟨b, hlen, heq⟩ := List.mem_iff_getElem.mp hmem
  rw [substrip_interval] at heq
  subst a
  refine ⟨_, _, _, ?_, innerRows_interval _⟩
  have hpos := List.length_pos_iff.mpr hne
  rw [intervalRows_length] at hpos
  exact hpos

private theorem sum_count_rows {m : ℕ} (bs : List (SelectionBlock m)) :
    (∑ j : Fin m, (bs.map fun b => if j ∈ b.rows then 1 else 0).sum) =
      (bs.map fun b => b.rows.card).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    simp

def depthVisits {m : ℕ} (blocks : List (SelectionBlock m)) (j : Fin m) : ℕ :=
  blocks.length + m * (blocks.map fun b => if j ∈ b.rows then 1 else 0).sum

/-- Inspect every nonempty block once per depth, and scan the columns only at
row incidences. The three sparse stages charge at most six quadratic passes. -/
theorem gridDepthVisits_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    ∑ j : Fin m, depthVisits (gridSelection u W D) j ≤ 6 * m ^ 2 := by
  let bs := gridSelection u W D
  have hr : (bs.map fun b => b.rows.card).sum ≤ 3 * m := by
    rw [gridSelection_rows hu D]
    exact Nat.mul_le_mul_left _ ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hb : bs.length ≤ (bs.map fun b => b.rows.card).sum := by
    have hl : bs.length = (bs.map fun _ => (1 : ℕ)).sum := by simp
    nth_rw 1 [hl]
    exact List.sum_le_sum (fun b hb => Finset.card_pos.mpr (gridSelection_valid D hb).1.1)
  simp only [depthVisits, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_count_rows]
  change m * bs.length + m * (bs.map fun b => b.rows.card).sum ≤ _
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (hb.trans hr)) (Nat.mul_le_mul_left _ hr)).trans_eq (by ring)

end Rubik.Cube.Slotnet61.IntegerScores
