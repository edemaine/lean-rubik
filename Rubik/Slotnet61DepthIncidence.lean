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
row incidences. The eleven sparse stages charge at most twenty-two quadratic passes. -/
theorem gridDepthVisits_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    ∑ j : Fin m, depthVisits (gridSelection u W D) j ≤ 22 * m ^ 2 := by
  let bs := gridSelection u W D
  have hr : (bs.map fun b => b.rows.card).sum ≤ 11 * m := by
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

private theorem count_in_chunks {m u : ℕ} (i : Fin 61) (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (h0 : 0 ∉ rows) (hn : rows.Nodup) (j : Fin m) :
    ((chunkSelection i u rows cols).map fun b => if j ∈ b.rows then (1 : ℕ) else 0).sum =
      rows.count j.succ := by
  let cs := RowChunks.chunks (substripWidth i u) rows
  have hcount (b : List (Fin (m + 1))) (hb : b ∈ cs) :
      (if j ∈ (innerDepths b).toFinset then (1 : ℕ) else 0) = b.count j.succ := by
    obtain ⟨hsub, _⟩ := RowChunks.mem_chunks _ _ _ hb
    have hz : 0 ∉ b := fun hz => h0 (hsub.subset hz)
    have he : j ∈ (innerDepths b).toFinset ↔ j.succ ∈ b :=
      List.mem_toFinset.trans (mem_innerDepths hz)
    by_cases h : j.succ ∈ b
    · rw [ite_eq_left (he.mpr h), List.count_eq_one_of_mem (hsub.nodup hn) h]
    · rw [ite_eq_right (fun h' => h (he.mp h')), List.count_eq_zero_of_not_mem h]
  have he (bs : List (List (Fin (m + 1)))) (hbs : ∀ b ∈ bs, b ∈ cs) :
      (((bs.filter (!·.isEmpty)).map fun b =>
        if j ∈ (innerDepths b).toFinset then (1 : ℕ) else 0).sum) = bs.flatten.count j.succ := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      specialize ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      have hb := hcount b (hbs _ List.mem_cons_self)
      cases b with
      | nil => simpa using ih
      | cons hd tl =>
        simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ite_true,
          List.map_cons, List.sum_cons, List.flatten_cons, List.count_append, ih, hb]
  have hcs := RowChunks.chunks_flatten (substripWidth i u) (substripWidth_pos i hu) rows
  simp only [chunkSelection, List.map_map, Function.comp_def]
  exact (he cs (fun _ h => h)).trans (congrArg (List.count j.succ) hcs)

private theorem one_strip_contains {m W : ℕ} (D : Finset (Fin m)) (j : Fin m) :
    ((List.range (m / W + 1)).map fun k =>
      (depthList (stripRowsWithin D W k)).count j.succ).sum ≤ 1 := by
  have hc (k : ℕ) :
      (depthList (stripRowsWithin D W k)).count j.succ ≤
        if k = j.val / W then 1 else 0 := by
    by_cases h : k = j.val / W
    · rw [ite_eq_left h]
      by_cases hmem : j.succ ∈ depthList (stripRowsWithin D W k)
      · exact (List.count_eq_one_of_mem (depthList_nodup _) hmem).le
      · simp [List.count_eq_zero_of_not_mem hmem]
    · have hn : j.succ ∉ depthList (stripRowsWithin D W k) := by
        rw [mem_depthList]
        intro he
        apply h
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2).symm
      rw [ite_eq_right h, List.count_eq_zero_of_not_mem hn]
  have he (xs : List ℕ) :
      (xs.map fun k => if k = j.val / W then 1 else 0).sum =
        (xs.filter fun k => decide (k = j.val / W)).length := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
      by_cases h : a = j.val / W <;> simp [h, ih, Nat.add_comm]
  refine (List.sum_le_sum (fun k _ => hc k)).trans ?_
  rw [he, equal_filter _ List.nodup_range]
  split <;> simp

theorem rowIncidences_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    ((gridSelection u W D).map fun b => if j ∈ b.rows then (1 : ℕ) else 0).sum ≤ 11 := by
  simp only [gridSelection, partitionStrips, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def]
  have he (k : ℕ) : ((sparseStages.map fun i =>
      ((chunkSelection i u (depthList (stripRowsWithin D W k))
        (depthList (D \ stripRowsWithin D W k))).map fun b =>
          if j ∈ b.rows then (1 : ℕ) else 0).sum).sum) =
        11 * (depthList (stripRowsWithin D W k)).count j.succ := by
    let R := depthList (stripRowsWithin D W k)
    have hh (i : Fin 61) := count_in_chunks i hu R (depthList (D \ stripRowsWithin D W k))
      (depthList_nonzero _) (depthList_nodup _) j
    simp only [← show R = depthList (stripRowsWithin D W k) from rfl, hh, sparseStages, sparseStageList,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  simp only [he, List.sum_map_mul_left]
  exact (Nat.mul_le_mul_left _ (one_strip_contains D j)).trans_eq (Nat.mul_one _)

private theorem grid_columns_nodup {m u W : ℕ} (D : Finset (Fin m))
    {b : SelectionBlock m} (hb : b ∈ gridSelection u W D) : b.columns.Nodup := by
  obtain ⟨p, hp, hh⟩ := List.mem_flatMap.mp hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hh
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
  apply List.Nodup.of_map (f := Fin.succ)
  rw [map_succ_innerDepths _ (depthList_nonzero _)]
  exact depthList_nodup _

/-- A depth is a row in at most eleven blocks and a column at most once
per other block. Its complete incidence list has linear length. -/
theorem gridAdjacent_length_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m) :
    (adjacent (gridSelection u W D) j).length ≤ 22 * m := by
  let bs := gridSelection u W D
  have hlen : bs.length ≤ 11 * m := by
    have hl : bs.length = (bs.map fun _ => (1 : ℕ)).sum := by simp
    calc
      _ ≤ (bs.map fun b => b.rows.card).sum := by
        rw [hl]
        exact List.sum_le_sum (fun b hb => Finset.card_pos.mpr (gridSelection_valid D hb).1.1)
      _ ≤ _ := by
        rw [gridSelection_rows hu D]
        exact Nat.mul_le_mul_left _ ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hb (b : SelectionBlock m) (hb : b ∈ bs) :
      ((b.columns.map fun c => (⟨b.stage, b.rows, c⟩ : Entry m)).filter (·.touched j)).length ≤
        1 + m * (if j ∈ b.rows then 1 else 0) := by
    rw [← scanBlock_eq b.stage b.rows b.columns j (decide (j ∈ b.columns))
      (grid_columns_nodup D hb) (by simp)]
    by_cases hr : j ∈ b.rows
    · simp only [scanBlock, hr, ite_true, Nat.mul_one, List.length_map]
      exact ((gridSelection_valid D hb).2).trans (by omega)
    · simp only [scanBlock, hr, ite_false, Nat.mul_zero, Nat.add_zero]
      split <;> simp
  rw [adjacent, entries, List.filter_flatMap, List.length_flatMap]
  calc
    _ ≤ (bs.map fun b => 1 + m * (if j ∈ b.rows then 1 else 0)).sum :=
      List.sum_le_sum hb
    _ = bs.length + m * (bs.map fun b => if j ∈ b.rows then 1 else 0).sum := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp
    _ ≤ 11 * m + m * 11 := Nat.add_le_add hlen (Nat.mul_le_mul_left _ (rowIncidences_le hu D j))
    _ = _ := by ring

private theorem stage_row_incidence {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (s : Fin 61) (j : Fin m) :
    ((gridSelection u W D).map fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum ≤ 1 := by
  simp only [gridSelection, partitionStrips, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  have he (k : ℕ) :
      ((sparseStages.map fun i =>
        ((chunkSelection i u (depthList (stripRowsWithin D W k)) (depthList (D \ stripRowsWithin D W k))).map
          fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum).sum) ≤
        (depthList (stripRowsWithin D W k)).count j.succ := by
    let R := depthList (stripRowsWithin D W k)
    let C := depthList (D \ stripRowsWithin D W k)
    let n := R.count j.succ
    have hstage (i : Fin 61) :
        ((chunkSelection i u R C).map fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum =
          if i = s then n else 0 := by
      by_cases h : i = s
      · have hh := count_in_chunks i hu R C (depthList_nonzero _) (depthList_nodup _) j
        unfold chunkSelection at hh ⊢
        simpa only [List.map_map, Function.comp_def, h, true_and, ite_true, n] using hh
      · simp only [chunkSelection, List.map_map, Function.comp_def, h, false_and, ite_false]
        simp
    change ((sparseStages.map fun i => ((chunkSelection i u R C).map fun b =>
      if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum).sum) ≤ n
    simp only [hstage]
    have hs (xs : List (Fin 61)) : (xs.map fun i => if i = s then n else 0).sum =
        ((xs.filter fun i => decide (i = s)).map fun _ => n).sum := by
      induction xs with
      | nil => rfl
      | cons i xs ih => by_cases h : i = s <;> simp [h, ih]
    rw [hs, equal_filter _ (by decide : sparseStages.Nodup)]
    split <;> simp
  exact (List.sum_le_sum (fun k _ => he k)).trans (one_strip_contains D j)

/-- There is one event per stage, nonempty row block, and outside column. -/
theorem gridEntries_nodup {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    (entries (gridSelection u W D)).Nodup := by
  classical
  apply List.nodup_iff_count_le_one.mpr
  intro e
  by_cases he : e ∈ entries (gridSelection u W D)
  · obtain ⟨b, hb, hcols⟩ := List.mem_flatMap.mp he
    obtain ⟨c, _, hc⟩ := List.mem_map.mp hcols
    have hne : e.rows.Nonempty := by
      rw [← hc]
      exact (gridSelection_valid D hb).1.1
    obtain ⟨j, hj⟩ := hne
    let bs := gridSelection u W D
    let cols (b : SelectionBlock m) := b.columns.map fun c => (⟨b.stage, b.rows, c⟩ : Entry m)
    have hper (b : SelectionBlock m) (hb : b ∈ bs) :
        (cols b).count e ≤ if b.stage = e.stage ∧ j ∈ b.rows then 1 else 0 := by
      by_cases hc : e ∈ cols b
      · have hn : (cols b).Nodup := (grid_columns_nodup D hb).map
          (fun _ _ h => congrArg Entry.column h)
        obtain ⟨c, _, hce⟩ := List.mem_map.mp hc
        have hs : b.stage = e.stage := congrArg Entry.stage hce
        have hr : b.rows = e.rows := congrArg Entry.rows hce
        rw [List.count_eq_one_of_mem hn hc, ite_eq_left ⟨hs, hr.symm ▸ hj⟩]
      · rw [List.count_eq_zero_of_not_mem hc]
        exact Nat.zero_le _
    have hsum (ys : List (SelectionBlock m)) :
        (ys.flatMap cols).count e = (ys.map fun b => (cols b).count e).sum := by
      induction ys with
      | nil => rfl
      | cons b ys ih => simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
    change (bs.flatMap cols).count e ≤ 1
    rw [hsum]
    exact (List.sum_le_sum hper).trans (stage_row_incidence hu D e.stage j)
  · rw [List.count_eq_zero_of_not_mem he]
    decide

theorem gridBlock_eq_of_stage_row {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (j : Fin m)
    {b c : SelectionBlock m} (hb : b ∈ gridSelection u W D) (hc : c ∈ gridSelection u W D)
    (he : b.stage = c.stage) (hjb : j ∈ b.rows) (hjc : j ∈ c.rows) :
    b = c := by
  let P (x : SelectionBlock m) := x.stage = c.stage ∧ j ∈ x.rows
  let xs := (gridSelection u W D).filter fun x => decide (P x)
  have hlen (bs : List (SelectionBlock m)) :
      (bs.filter fun x => decide (P x)).length = (bs.map fun x => if P x then 1 else 0).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => by_cases h : P b <;> simp [h, ih, Nat.add_comm]
  have hk : xs.length ≤ 1 := (hlen _).trans_le (stage_row_incidence hu D c.stage j)
  have hbb : b ∈ xs := List.mem_filter.mpr ⟨hb, decide_eq_true ⟨he, hjb⟩⟩
  have hcc : c ∈ xs := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨rfl, hjc⟩⟩
  cases hs : xs with
  | nil => simp [hs] at hbb
  | cons a ys =>
    rw [hs, List.length_cons] at hk
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [hs, hy, List.mem_singleton] at hbb hcc
    exact hbb.trans hcc.symm

def entryAt {m d W : ℕ} (i : Fin 61) (u : ℕ) (r c : Fin m)
    (hm : d ≤ m) (hr : r.val < d) (hW : 0 < W) : Entry m :=
  ⟨i, Finset.univ.map (rowInterval (rowBlock_fit (width := substripWidth i u) hm hr hW)), c⟩

theorem entryAt_mem {m d u W : ℕ} (hu : 0 < u) (hm : d ≤ m)
    (hW : 0 < W) (i : Fin 61) (hi : i ∈ sparseStages) (r c : Fin m)
    (hr : r.val < d) (hc : c.val < d) (hdis : c.val / W ≠ r.val / W) :
    entryAt i u r c hm hr hW ∈ entries (gridSelection u W (activeDepths m d)) := by
  let k := r.val / W
  let S := stripRowsWithin (activeDepths m d) W k
  let rows := depthList S
  let cols := depthList (activeDepths m d \ S)
  obtain ⟨hidx, he⟩ := rowBlock_eq (width := substripWidth i u) hm hW r hr
  let b := intervalRows (rowBlock_fit (width := substripWidth i u) hm hr hW)
  have hb : b ∈ RowChunks.chunks (substripWidth i u) rows := by
    change intervalRows _ ∈ _
    rw [← he]
    exact List.getElem_mem hidx
  have hpos : 0 < rowBlockHeight d W (substripWidth i u) r.val := by
    have h := rowBlock_contains_row hr hW (substripWidth_pos i hu)
    omega
  have hnonempty : !b.isEmpty = true := by
    have h : 0 < b.length := by
      rw [intervalRows_length]
      exact hpos
    simpa using List.length_pos_iff.mp h
  have hcol : c ∈ innerDepths cols := by
    rw [mem_innerDepths (depthList_nonzero _), mem_depthList]
    simp [S, k, activeDepths, stripRowsWithin, RectangleStage.stripRows, hc, hdis]
  apply List.mem_flatMap.mpr
  refine ⟨⟨i, (innerDepths b).toFinset, innerDepths cols⟩, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨(rows, cols), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
    · apply List.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right r.isLt.le)
    · exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hnonempty⟩, rfl⟩⟩
  · apply List.mem_map.mpr
    exact ⟨c, hcol, by simp only [entryAt, b, innerRows_interval]⟩

section

variable (stages : List (Fin 61)) (width : Fin 61 → ℕ)

/-- Traverse the blocks in the same order as the selection proof. The
arithmetic test for column membership avoids a search through the columns. -/
def scanDepthFor {m : ℕ} (d W : ℕ) (j : Fin m) : List (Entry m) :=
  (List.range (m / W + 1)).flatMap fun k =>
    let rows := depthList (stripRowsWithin (activeDepths m d) W k)
    let cols := BlockRecords.outside m d W k
    let isColumn := decide (j.val < d ∧ j.val / W ≠ k)
    stages.flatMap fun i =>
      ((RowChunks.chunks (width i) rows).filter (!·.isEmpty)).flatMap fun b =>
        scanBlock i (innerDepths b).toFinset cols j isColumn

theorem scanDepth_eqFor {m : ℕ} (d W : ℕ) (j : Fin m) :
    scanDepthFor stages width d W j = adjacent (gridSelectionFor stages width W (activeDepths m d)) j := by
  simp only [scanDepthFor, adjacent, entries, gridSelectionFor, partitionStrips, chunkSelectionFor,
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

/-- Every event has a consecutive row interval, so its cache can be addressed
by the stage, the first row, and the column. -/
theorem entry_intervalFor {m d W : ℕ} (hd : d ≤ m) (hW : 0 < W) {e : Entry m}
    (he : e ∈ entries (gridSelectionFor stages width W (activeDepths m d))) :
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
  change a ∈ RowChunks.chunks (width i)
    (depthList (stripRowsWithin (activeDepths m d) W k)) at hmem
  rw [strip_interval hd hW] at hmem
  obtain ⟨b, hlen, heq⟩ := List.mem_iff_getElem.mp hmem
  rw [substrip_interval] at heq
  subst a
  refine ⟨_, _, _, ?_, innerRows_interval _⟩
  have hpos := List.length_pos_iff.mpr hne
  rw [intervalRows_length] at hpos
  exact hpos

private theorem count_in_chunksFor {m : ℕ} (i : Fin 61) (w : ℕ) (hw : 0 < w)
    (rows cols : List (Fin (m + 1))) (h0 : 0 ∉ rows) (hn : rows.Nodup) (j : Fin m) :
    ((chunkSelectionFor i w rows cols).map fun b => if j ∈ b.rows then (1 : ℕ) else 0).sum =
      rows.count j.succ := by
  let cs := RowChunks.chunks w rows
  have hcount (b : List (Fin (m + 1))) (hb : b ∈ cs) :
      (if j ∈ (innerDepths b).toFinset then (1 : ℕ) else 0) = b.count j.succ := by
    obtain ⟨hsub, _⟩ := RowChunks.mem_chunks _ _ _ hb
    have hz : 0 ∉ b := fun hz => h0 (hsub.subset hz)
    have he : j ∈ (innerDepths b).toFinset ↔ j.succ ∈ b :=
      List.mem_toFinset.trans (mem_innerDepths hz)
    by_cases h : j.succ ∈ b
    · rw [ite_eq_left (he.mpr h), List.count_eq_one_of_mem (hsub.nodup hn) h]
    · rw [ite_eq_right (fun h' => h (he.mp h')), List.count_eq_zero_of_not_mem h]
  have he (bs : List (List (Fin (m + 1)))) (hbs : ∀ b ∈ bs, b ∈ cs) :
      (((bs.filter (!·.isEmpty)).map fun b =>
        if j ∈ (innerDepths b).toFinset then (1 : ℕ) else 0).sum) = bs.flatten.count j.succ := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      specialize ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      have hb := hcount b (hbs _ List.mem_cons_self)
      cases b with
      | nil => simpa using ih
      | cons hd tl =>
        simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ite_true,
          List.map_cons, List.sum_cons, List.flatten_cons, List.count_append, ih, hb]
  have hcs := RowChunks.chunks_flatten w hw rows
  simp only [chunkSelectionFor, List.map_map, Function.comp_def]
  exact (he cs (fun _ h => h)).trans (congrArg (List.count j.succ) hcs)

theorem rowIncidences_leFor {m W : ℕ} (hw : ∀ i, 0 < width i) (D : Finset (Fin m)) (j : Fin m) :
    ((gridSelectionFor stages width W D).map fun b => if j ∈ b.rows then (1 : ℕ) else 0).sum ≤ stages.length := by
  simp only [gridSelectionFor, partitionStrips, List.flatMap_def, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def]
  have he (k : ℕ) : ((stages.map fun i =>
      ((chunkSelectionFor i (width i) (depthList (stripRowsWithin D W k))
        (depthList (D \ stripRowsWithin D W k))).map fun b =>
          if j ∈ b.rows then (1 : ℕ) else 0).sum).sum) =
        stages.length * (depthList (stripRowsWithin D W k)).count j.succ := by
    let R := depthList (stripRowsWithin D W k)
    have hh := List.map_congr_left (l := stages) (g := fun _ => R.count j.succ)
      (fun i _ => count_in_chunksFor i (width i) (hw i) R (depthList (D \ stripRowsWithin D W k)) (depthList_nonzero _) (depthList_nodup _) j)
    rw [hh]
    simp [R, Nat.mul_comm]
  simp only [he, List.sum_map_mul_left]
  exact (Nat.mul_le_mul_left _ (one_strip_contains D j)).trans_eq (Nat.mul_one _)

private theorem grid_columns_nodupFor {m W : ℕ} (D : Finset (Fin m))
    {b : SelectionBlock m} (hb : b ∈ gridSelectionFor stages width W D) : b.columns.Nodup := by
  obtain ⟨p, hp, hh⟩ := List.mem_flatMap.mp hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hh
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
  apply List.Nodup.of_map (f := Fin.succ)
  rw [map_succ_innerDepths _ (depthList_nonzero _)]
  exact depthList_nodup _

/-- A depth is a row in at most eleven blocks and a column at most once
per other block. Its complete incidence list has linear length. -/
theorem gridAdjacent_length_leFor {m W : ℕ} (hw : ∀ i, 0 < width i) (D : Finset (Fin m)) (j : Fin m) :
    (adjacent (gridSelectionFor stages width W D) j).length ≤ 2 * stages.length * m := by
  let bs := gridSelectionFor stages width W D
  have hlen : bs.length ≤ stages.length * m := by
    have hl : bs.length = (bs.map fun _ => (1 : ℕ)).sum := by simp
    calc
      _ ≤ (bs.map fun b => b.rows.card).sum := by
        rw [hl]
        exact List.sum_le_sum (fun b hb => (gridSelection_valid_for D hb).1.1)
      _ ≤ _ := by
        rw [gridSelection_rows_for stages width (fun i _ => hw i) D]
        exact Nat.mul_le_mul_left _ ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hb (b : SelectionBlock m) (hb : b ∈ bs) :
      ((b.columns.map fun c => (⟨b.stage, b.rows, c⟩ : Entry m)).filter (·.touched j)).length ≤
        1 + m * (if j ∈ b.rows then 1 else 0) := by
    rw [← scanBlock_eq b.stage b.rows b.columns j (decide (j ∈ b.columns))
      (grid_columns_nodupFor stages width D hb) (by simp)]
    by_cases hr : j ∈ b.rows
    · simp only [scanBlock, hr, ite_true, Nat.mul_one, List.length_map]
      exact ((gridSelection_valid_for D hb).2).trans (by omega)
    · simp only [scanBlock, hr, ite_false, Nat.mul_zero, Nat.add_zero]
      split <;> simp
  rw [adjacent, entries, List.filter_flatMap, List.length_flatMap]
  calc
    _ ≤ (bs.map fun b => 1 + m * (if j ∈ b.rows then 1 else 0)).sum :=
      List.sum_le_sum hb
    _ = bs.length + m * (bs.map fun b => if j ∈ b.rows then 1 else 0).sum := by
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp
    _ ≤ stages.length * m + m * stages.length := Nat.add_le_add hlen (Nat.mul_le_mul_left _ (rowIncidences_leFor stages width hw D j))
    _ = _ := by ring

private theorem stage_row_incidenceFor {m W : ℕ} (hw : ∀ i, 0 < width i) (hstageNd : stages.Nodup) (D : Finset (Fin m))
    (s : Fin 61) (j : Fin m) :
    ((gridSelectionFor stages width W D).map fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum ≤ 1 := by
  simp only [gridSelectionFor, partitionStrips, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]
  have he (k : ℕ) :
      ((stages.map fun i =>
        ((chunkSelectionFor i (width i) (depthList (stripRowsWithin D W k)) (depthList (D \ stripRowsWithin D W k))).map
          fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum).sum) ≤
        (depthList (stripRowsWithin D W k)).count j.succ := by
    let R := depthList (stripRowsWithin D W k)
    let C := depthList (D \ stripRowsWithin D W k)
    let n := R.count j.succ
    have hstage (i : Fin 61) :
        ((chunkSelectionFor i (width i) R C).map fun b => if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum =
          if i = s then n else 0 := by
      by_cases h : i = s
      · have hh := count_in_chunksFor i (width i) (hw i) R C (depthList_nonzero _) (depthList_nodup _) j
        unfold chunkSelectionFor at hh ⊢
        simpa only [List.map_map, Function.comp_def, h, true_and, ite_true, n] using hh
      · simp only [chunkSelectionFor, List.map_map, Function.comp_def, h, false_and, ite_false]
        simp
    change ((stages.map fun i => ((chunkSelectionFor i (width i) R C).map fun b =>
      if b.stage = s ∧ j ∈ b.rows then (1 : ℕ) else 0).sum).sum) ≤ n
    simp only [hstage]
    have hs (xs : List (Fin 61)) : (xs.map fun i => if i = s then n else 0).sum =
        ((xs.filter fun i => decide (i = s)).map fun _ => n).sum := by
      induction xs with
      | nil => rfl
      | cons i xs ih => by_cases h : i = s <;> simp [h, ih]
    rw [hs, equal_filter _ hstageNd]
    split <;> simp
  exact (List.sum_le_sum (fun k _ => he k)).trans (one_strip_contains D j)

/-- There is one event per stage, nonempty row block, and outside column. -/
theorem gridEntries_nodupFor {m W : ℕ} (hw : ∀ i, 0 < width i) (hstageNd : stages.Nodup) (D : Finset (Fin m)) :
    (entries (gridSelectionFor stages width W D)).Nodup := by
  classical
  apply List.nodup_iff_count_le_one.mpr
  intro e
  by_cases he : e ∈ entries (gridSelectionFor stages width W D)
  · obtain ⟨b, hb, hcols⟩ := List.mem_flatMap.mp he
    obtain ⟨c, _, hc⟩ := List.mem_map.mp hcols
    have hne : e.rows.Nonempty := by
      rw [← hc]
      exact Finset.card_pos.mp (gridSelection_valid_for D hb).1.1
    obtain ⟨j, hj⟩ := hne
    let bs := gridSelectionFor stages width W D
    let cols (b : SelectionBlock m) := b.columns.map fun c => (⟨b.stage, b.rows, c⟩ : Entry m)
    have hper (b : SelectionBlock m) (hb : b ∈ bs) :
        (cols b).count e ≤ if b.stage = e.stage ∧ j ∈ b.rows then 1 else 0 := by
      by_cases hc : e ∈ cols b
      · have hn : (cols b).Nodup := (grid_columns_nodupFor stages width D hb).map
          (fun _ _ h => congrArg Entry.column h)
        obtain ⟨c, _, hce⟩ := List.mem_map.mp hc
        have hs : b.stage = e.stage := congrArg Entry.stage hce
        have hr : b.rows = e.rows := congrArg Entry.rows hce
        rw [List.count_eq_one_of_mem hn hc, ite_eq_left ⟨hs, hr.symm ▸ hj⟩]
      · rw [List.count_eq_zero_of_not_mem hc]
        exact Nat.zero_le _
    have hsum (ys : List (SelectionBlock m)) :
        (ys.flatMap cols).count e = (ys.map fun b => (cols b).count e).sum := by
      induction ys with
      | nil => rfl
      | cons b ys ih => simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
    change (bs.flatMap cols).count e ≤ 1
    rw [hsum]
    exact (List.sum_le_sum hper).trans (stage_row_incidenceFor stages width hw hstageNd D e.stage j)
  · rw [List.count_eq_zero_of_not_mem he]
    decide

theorem gridBlock_eq_of_stage_rowFor {m W : ℕ} (hw : ∀ i, 0 < width i) (hstageNd : stages.Nodup) (D : Finset (Fin m)) (j : Fin m)
    {b c : SelectionBlock m} (hb : b ∈ gridSelectionFor stages width W D) (hc : c ∈ gridSelectionFor stages width W D)
    (he : b.stage = c.stage) (hjb : j ∈ b.rows) (hjc : j ∈ c.rows) :
    b = c := by
  let P (x : SelectionBlock m) := x.stage = c.stage ∧ j ∈ x.rows
  let xs := (gridSelectionFor stages width W D).filter fun x => decide (P x)
  have hlen (bs : List (SelectionBlock m)) :
      (bs.filter fun x => decide (P x)).length = (bs.map fun x => if P x then 1 else 0).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => by_cases h : P b <;> simp [h, ih, Nat.add_comm]
  have hk : xs.length ≤ 1 := (hlen _).trans_le (stage_row_incidenceFor stages width hw hstageNd D c.stage j)
  have hbb : b ∈ xs := List.mem_filter.mpr ⟨hb, decide_eq_true ⟨he, hjb⟩⟩
  have hcc : c ∈ xs := List.mem_filter.mpr ⟨hc, decide_eq_true ⟨rfl, hjc⟩⟩
  cases hs : xs with
  | nil => simp [hs] at hbb
  | cons a ys =>
    rw [hs, List.length_cons] at hk
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [hs, hy, List.mem_singleton] at hbb hcc
    exact hbb.trans hcc.symm

def entryAtFor {m d W : ℕ} (i : Fin 61) (w : ℕ) (r c : Fin m)
    (hm : d ≤ m) (hr : r.val < d) (hW : 0 < W) : Entry m :=
  ⟨i, Finset.univ.map (rowInterval (rowBlock_fit (width := w) hm hr hW)), c⟩

theorem entryAt_memFor {m d W : ℕ} (hw : ∀ i, 0 < width i) (hm : d ≤ m)
    (hW : 0 < W) (i : Fin 61) (hi : i ∈ stages) (r c : Fin m)
    (hr : r.val < d) (hc : c.val < d) (hdis : c.val / W ≠ r.val / W) :
    entryAtFor i (width i) r c hm hr hW ∈ entries (gridSelectionFor stages width W (activeDepths m d)) := by
  let k := r.val / W
  let S := stripRowsWithin (activeDepths m d) W k
  let rows := depthList S
  let cols := depthList (activeDepths m d \ S)
  obtain ⟨hidx, he⟩ := rowBlock_eq (width := width i) hm hW r hr
  let b := intervalRows (rowBlock_fit (width := width i) hm hr hW)
  have hb : b ∈ RowChunks.chunks (width i) rows := by
    change intervalRows _ ∈ _
    rw [← he]
    exact List.getElem_mem hidx
  have hpos : 0 < rowBlockHeight d W (width i) r.val := by
    have h := rowBlock_contains_row hr hW (hw i)
    omega
  have hnonempty : !b.isEmpty = true := by
    have h : 0 < b.length := by
      rw [intervalRows_length]
      exact hpos
    simpa using List.length_pos_iff.mp h
  have hcol : c ∈ innerDepths cols := by
    rw [mem_innerDepths (depthList_nonzero _), mem_depthList]
    simp [S, k, activeDepths, stripRowsWithin, RectangleStage.stripRows, hc, hdis]
  apply List.mem_flatMap.mpr
  refine ⟨⟨i, (innerDepths b).toFinset, innerDepths cols⟩, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨(rows, cols), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
    · apply List.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right r.isLt.le)
    · exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hnonempty⟩, rfl⟩⟩
  · apply List.mem_map.mpr
    exact ⟨c, hcol, by simp only [entryAtFor, b, innerRows_interval]⟩

end

end Rubik.Cube.Slotnet61.IntegerScores
