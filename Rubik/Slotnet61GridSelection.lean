module

public import Rubik.Slotnet61Budget
public import Rubik.Slotnet61RowSelection
import Mathlib.Tactic

/-! Build the incidence lists for the three sparse stages of the cube grid. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset Slotnet59 ColumnConditionalExpectation

def sparseStages : List (Fin 61) := [0, 1, 31]

theorem mem_sparseStages (i : Fin 61) : i ∈ sparseStages ↔ i = 0 ∨ i = 1 ∨ i = 31 := by
  simp [sparseStages]

/-- Convert a list of nonzero move depths into row indices. -/
def innerDepths {m : ℕ} (ds : List (Fin (m + 1))) : List (Fin m) :=
  ds.filterMap (Fin.cases none some)

theorem map_succ_innerDepths {m : ℕ} (ds : List (Fin (m + 1))) (h : 0 ∉ ds) :
    (innerDepths ds).map Fin.succ = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      cases d using Fin.cases with
      | zero => exact (h (by simp)).elim
      | succ d =>
          simp only [innerDepths, List.filterMap_cons, Fin.cases_succ, List.map_cons, List.cons.injEq,
            true_and]
          exact ih (fun ha => h (List.mem_cons_of_mem _ ha))

theorem innerDepths_length {m : ℕ} (ds : List (Fin (m + 1))) (h : 0 ∉ ds) :
    (innerDepths ds).length = ds.length := by
  simpa only [List.length_map] using congrArg List.length (map_succ_innerDepths ds h)

theorem mem_innerDepths {m : ℕ} {ds : List (Fin (m + 1))} {d : Fin m} (h : 0 ∉ ds) :
    d ∈ innerDepths ds ↔ d.succ ∈ ds := by
  have he := map_succ_innerDepths ds h
  constructor
  · intro hd
    rw [← he]
    exact List.mem_map_of_mem hd
  · intro hd
    have hm : d.succ ∈ (innerDepths ds).map Fin.succ := by rwa [he]
    obtain ⟨a, ha, ha'⟩ := List.mem_map.mp hm
    exact Fin.succ_injective m ha' ▸ ha

private theorem innerDepths_card {m : ℕ} (ds : List (Fin (m + 1))) (h : 0 ∉ ds)
    (hd : ds.Nodup) : (innerDepths ds).toFinset.card = ds.length := by
  have hn : (innerDepths ds).Nodup := List.Nodup.of_map (f := Fin.succ)
    (by rwa [map_succ_innerDepths ds h])
  rw [List.toFinset_card_of_nodup hn, innerDepths_length ds h]

def chunkSelection {m : ℕ} (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1))) :
    List (SelectionBlock m) :=
  ((RowChunks.chunks (substripWidth i u) rows).filter fun b => !b.isEmpty).map fun b =>
    ⟨i, (innerDepths b).toFinset, innerDepths cols⟩

def gridSelection {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : List (SelectionBlock m) :=
  (partitionStrips D W).flatMap fun (rows, cols) =>
    sparseStages.flatMap fun i => chunkSelection i u rows cols

private theorem chunk_mem {m u : ℕ} {i : Fin 61} {rows cols : List (Fin (m + 1))}
    {b : SelectionBlock m} (h : b ∈ chunkSelection i u rows cols) :
    ∃ rs ∈ RowChunks.chunks (substripWidth i u) rows,
      rs ≠ [] ∧ b = ⟨i, (innerDepths rs).toFinset, innerDepths cols⟩ := by
  obtain ⟨rs, hmem, rfl⟩ := List.mem_map.mp h
  have hh := List.mem_filter.mp hmem
  exact ⟨rs, hh.1, by simpa using hh.2, rfl⟩

theorem gridSelection_valid {m u W : ℕ} (D : Finset (Fin m)) {b : SelectionBlock m}
    (h : b ∈ gridSelection u W D) : b.Valid u ∧ b.columns.length ≤ m := by
  obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp h
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  let S := stripRowsWithin D W k
  obtain ⟨i, _, hb'⟩ := List.mem_flatMap.mp hb
  obtain ⟨rs, hr, hn, rfl⟩ := chunk_mem hb'
  obtain ⟨hsub, hlen⟩ := RowChunks.mem_chunks _ _ _ hr
  have h0 : 0 ∉ rs := fun hh => depthList_nonzero S (hsub.subset hh)
  have hN := hsub.nodup (depthList_nodup S)
  have hc0 := depthList_nonzero (D \ S)
  have hcount := innerDepths_card rs h0 hN
  refine ⟨⟨card_pos.mp (by rw [hcount]; exact List.length_pos_iff.mpr hn),
      hcount.trans_le hlen, ?_⟩, ?_⟩
  · intro c hc he
    have hcol := (mem_depthList _ _).mp ((mem_innerDepths hc0).mp hc)
    have hrow := (mem_depthList S _).mp (hsub.subset ((mem_innerDepths h0).mp (List.mem_toFinset.mp he)))
    exact (Finset.mem_sdiff.mp hcol).2 hrow
  · rw [innerDepths_length _ hc0]
    simpa only [depthList, List.length_map, length_sort, Fintype.card_fin] using card_le_univ (D \ S)

private theorem sum_length_filter_nonempty {X : Type*} (ls : List (List X)) :
    ((ls.filter fun b => !b.isEmpty).map List.length).sum = ls.flatten.length := by
  induction ls with
  | nil => simp
  | cons a as ih =>
      cases a
      · simp [ih]
      · simp [ih]; omega

theorem chunkSelection_rows {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (h0 : 0 ∉ rows) (hn : rows.Nodup) :
    ((chunkSelection i u rows cols).map fun b => b.rows.card).sum = rows.length := by
  unfold chunkSelection
  rw [List.map_map]
  have hflat := RowChunks.chunks_flatten (substripWidth i u) (substripWidth_pos i hu) rows
  rw [← congrArg List.length hflat, ← sum_length_filter_nonempty]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨hsub, _⟩ := RowChunks.mem_chunks _ _ _ ((List.mem_filter.mp hb).1)
  exact innerDepths_card b (fun h => h0 (hsub.subset h)) (hsub.nodup hn)

theorem gridSelection_rows {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    ((gridSelection u W D).map fun b => b.rows.card).sum = 3 * D.card := by
  simp only [gridSelection, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def]
  rw [← partition_row_count (W := W) D, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  let S := stripRowsWithin D W k
  have h (i : Fin 61) := chunkSelection_rows i hu (depthList S) (depthList (D \ S))
    (depthList_nonzero S) (depthList_nodup S)
  simp [h, sparseStages, S]
  omega

/-- The actual cube incidence lists give at most six visits per ordered pair
of interior depths, before the constant work per permutation candidate. -/
theorem gridSelection_visits_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) :
    visits (SelectionBlock.events u scramble (gridSelection u W D)) ≤ 6 * m ^ 2 := by
  apply SelectionBlock.visits_events_le _ _ _ 3
  · exact fun _ h => (gridSelection_valid D h).1
  · exact fun _ h => (gridSelection_valid D h).2
  · rw [gridSelection_rows hu D]
    exact Nat.mul_le_mul_left _ ((card_le_univ D).trans_eq (Fintype.card_fin m))

private theorem setting_card {m : ℕ} (rows : List (Fin (m + 1))) (h : 0 ∉ rows)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (c : Fin m) :
    ((innerDepths rows).toFinset.filter fun r => choice c.succ r.succ).card =
      (OneTurnStage.columnSetting rows choice c.succ).card := by
  apply Finset.card_bij (fun r _ => r.succ)
  · intro r hr
    obtain ⟨hm, hb⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_innerDepths h).mp (List.mem_toFinset.mp hm)), hb⟩
  · exact fun r _ s _ he => Fin.succ_injective m he
  · intro r hr
    obtain ⟨hm, hb⟩ := mem_filter.mp hr
    have hm' := List.mem_toFinset.mp hm
    cases r using Fin.cases with
    | zero => exact (h hm').elim
    | succ a =>
        exact ⟨a, mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_innerDepths h).mpr hm'), hb⟩, rfl⟩

private theorem block_overweight {m : ℕ} (i : Fin 61) (hi : i ∈ sparseStages) (u : ℕ)
    (scramble : List (Move m)) (p : Fin m → EvenWires) (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) :
    ((innerDepths cols).map (SelectionBlock.overweight u scramble
      ⟨i, (innerDepths rows).toFinset, innerDepths cols⟩ p)).sum =
      (rows.length * (OneTurnStage.heavyColumns rows cols (substripLimit i u)
        (choicesFor (scramble ++ sampleRows p) (stageAt i))).length : ℕ) := by
  let R := (innerDepths rows).toFinset
  let K := substripLimit i u
  let choice := choicesFor (scramble ++ sampleRows p) (stageAt i)
  have he (c : Fin m) :
      SelectionBlock.overweight u scramble ⟨i, R, innerDepths cols⟩ p c =
        if K < (OneTurnStage.columnSetting rows choice c.succ).card then (rows.length : ℚ) else 0 := by
    unfold SelectionBlock.overweight
    have he' (r : Fin m) : choice c.succ r.succ =
        rareBit i (reachableColoring c.succ r.succ (scramble ++ sampleRows p)) :=
      routeBit_rare _ i ((mem_sparseStages i).mp hi)
    simp only [← he', setting_card rows hr0, R, K, innerDepths_card rows hr0 hr]
  have hfun : SelectionBlock.overweight u scramble ⟨i, R, innerDepths cols⟩ p =
      fun c => if K < (OneTurnStage.columnSetting rows choice c.succ).card then (rows.length : ℚ) else 0 :=
    funext he
  rw [hfun]
  have hsum (cs : List (Fin m)) :
      (cs.map fun c => if K < (OneTurnStage.columnSetting rows choice c.succ).card
        then (rows.length : ℚ) else 0).sum =
      (rows.length * (OneTurnStage.heavyColumns rows (cs.map Fin.succ) K choice).length : ℕ) := by
    induction cs with
    | nil => simp [OneTurnStage.heavyColumns]
    | cons c cs ih =>
        by_cases h : K < (OneTurnStage.columnSetting rows choice c.succ).card
        · simp [h, OneTurnStage.heavyColumns] at ih ⊢
          rw [ih]
          ring
        · simp [h, OneTurnStage.heavyColumns] at ih ⊢
          exact ih
  rw [hsum, map_succ_innerDepths cols hc0]

/-- The selected block costs are the overweight terms of the strip compiler. -/
theorem chunkSelection_overweight {m : ℕ} (i : Fin 61) (hi : i ∈ sparseStages) (u : ℕ)
    (scramble : List (Move m)) (p : Fin m → EvenWires) (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) :
    ((chunkSelection i u rows cols).map fun b =>
      (b.columns.map (SelectionBlock.overweight u scramble b p)).sum).sum =
      (overweightCost i u cols (choicesFor (scramble ++ sampleRows p) (stageAt i))
        (RowChunks.chunks (substripWidth i u) rows) : ℚ) := by
  let f (rs : List (Fin (m + 1))) : ℚ := (innerDepths cols).map
    (SelectionBlock.overweight u scramble ⟨i, (innerDepths rs).toFinset, innerDepths cols⟩ p) |>.sum
  let g (rs : List (Fin (m + 1))) : ℕ :=
    rs.length * (OneTurnStage.heavyColumns rs cols (substripLimit i u)
      (choicesFor (scramble ++ sampleRows p) (stageAt i))).length
  have hh (bs : List (List (Fin (m + 1)))) (hs : ∀ b ∈ bs, b.Sublist rows) :
      ((bs.filter fun b => !b.isEmpty).map f).sum = ((bs.map g).sum : ℚ) := by
    induction bs with
    | nil => simp
    | cons b rest ih =>
        have htail := ih (fun r h => hs r (List.mem_cons_of_mem _ h))
        have hsub := hs b (by simp)
        cases b with
        | nil => simpa [g] using htail
        | cons d ds =>
            simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ite_true, List.map_cons,
              List.sum_cons, Nat.cast_add, htail]
            have he : f (d :: ds) = (g (d :: ds) : ℚ) :=
              block_overweight i hi u scramble p _ cols (hsub.nodup hr)
                (fun h => hr0 (hsub.subset h)) hc0
            rw [he]
  simpa only [chunkSelection, List.map_map, Function.comp_def, overweightCost, f, g] using
    hh _ (fun b hb => (RowChunks.mem_chunks _ _ _ hb).1)

private theorem overweight_dense_eq_zero {m u : ℕ} (i : Fin 61) (hi : i ∉ sparseStages)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    overweightCost i u cols choice (RowChunks.chunks (substripWidth i u) rows) = 0 := by
  have hne (h : i = 0 ∨ i = 1 ∨ i = 31) := hi ((mem_sparseStages i).mpr h)
  have h0 : i ≠ 0 := fun h => hne (.inl h)
  have h1 : i ≠ 1 := fun h => hne (.inr (.inl h))
  have h31 : i ≠ 31 := fun h => hne (.inr (.inr h))
  have hlimit : substripLimit i u = substripWidth i u := by
    simp [substripWidth, substripLimit, h0, h1, h31]
  unfold overweightCost
  let bs := RowChunks.chunks (substripWidth i u) rows
  change (bs.map _).sum = 0
  have he : (bs.map fun b => b.length *
      (OneTurnStage.heavyColumns b cols (substripLimit i u) choice).length) = bs.map (fun _ => 0) := by
    apply List.map_congr_left
    intro b hb
    have hw := (RowChunks.mem_chunks _ _ _ hb).2
    have hs (col : Fin (m + 1)) : (OneTurnStage.columnSetting b choice col).card ≤ substripLimit i u :=
      (card_le_card (filter_subset _ _)).trans ((List.toFinset_card_le (l := b)).trans (hlimit ▸ hw))
    simp [OneTurnStage.heavyColumns, fun c => not_lt_of_ge (hs c)]
  rw [he]
  simp

private theorem stripSelection_overweight {m u : ℕ} (scramble : List (Move m))
    (p : Fin m → EvenWires) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) :
    (((sparseStages.flatMap fun i => chunkSelection i u rows cols).map fun b =>
      (b.columns.map (SelectionBlock.overweight u scramble b p)).sum).sum) =
    (stripOverweight u rows cols (choicesFor (scramble ++ sampleRows p)) : ℚ) := by
  let f (i : Fin 61) := overweightCost i u cols
    (choicesFor (scramble ++ sampleRows p) (stageAt i)) (RowChunks.chunks (substripWidth i u) rows)
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  have hmap : (sparseStages.map fun i => ((chunkSelection i u rows cols).map fun b =>
      (b.columns.map (SelectionBlock.overweight u scramble b p)).sum).sum) =
        sparseStages.map (fun i => (f i : ℚ)) :=
    List.map_congr_left fun i hi => chunkSelection_overweight i hi u scramble p rows cols hr hr0 hc0
  rw [hmap, ← List.sum_toFinset _ (by decide : sparseStages.Nodup), stripOverweight, Nat.cast_sum]
  apply Finset.sum_subset (subset_univ _)
  intro i _ hi
  exact_mod_cast overweight_dense_eq_zero i (fun h => hi (List.mem_toFinset.mpr h)) rows cols _

theorem gridSelection_overweight {m u W : ℕ} (D : Finset (Fin m)) (scramble : List (Move m))
    (p : Fin m → EvenWires) :
    (((gridSelection u W D).map fun b =>
      (b.columns.map (SelectionBlock.overweight u scramble b p)).sum).sum) =
    (gridOverweight u W D (choicesFor (scramble ++ sampleRows p)) : ℚ) := by
  simp only [gridSelection, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def, gridOverweight, Nat.cast_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  let S := stripRowsWithin D W k
  have h := stripSelection_overweight (u := u) scramble p _ _ (depthList_nodup S)
    (depthList_nonzero S) (depthList_nonzero (D \ S))
  simpa only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def] using h

/-- The greedy schedule meets the same move budget as the original
existence proof. Its selector can use the row incidence lists. -/
theorem gridSelection_overweight_chooseRows {m u W : ℕ} (hu : 0 < u)
    (alphabet : List EvenWires) (hall : ∀ a, a ∈ alphabet)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    let p := SelectionBlock.chooseRows alphabet u scramble (gridSelection u W D)
    (gridOverweight u W D (choicesFor (scramble ++ sampleRows p)) : ℝ) ≤
      61 * m ^ 2 * (15 / 16 : ℝ) ^ u := by
  dsimp only
  let bs := gridSelection u W D
  have hb (b : SelectionBlock m) (h : b ∈ bs) := (gridSelection_valid D h).1
  have h := SelectionBlock.overweight_chooseRows_le alphabet hall u scramble bs hb
  dsimp only at h
  rw [gridSelection_overweight D scramble] at h
  have hsum (xs : List (SelectionBlock m)) :
      (xs.map fun b => (b.rows.card : ℚ) * b.columns.length).sum ≤
      (xs.map fun b => (b.columns.length * (b.rows.card + 1) : ℕ)).sum := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at ih ⊢
        apply add_le_add _ ih
        rw [mul_comm (b.rows.card : ℚ)]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
  have hsum' := hsum bs
  rw [← SelectionBlock.visits_events_eq u scramble bs hb] at hsum'
  have hv : (visits (SelectionBlock.events u scramble bs) : ℚ) ≤ 61 * m ^ 2 := by
    exact_mod_cast (gridSelection_visits_le hu D scramble).trans
      (Nat.mul_le_mul_right (m ^ 2) (by decide : 6 ≤ 61))
  have hq := h.trans (mul_le_mul_of_nonneg_right (hsum'.trans hv) (by positivity))
  have hR := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hR
  exact hR

theorem gridSelection_budget {m u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (alphabet : List EvenWires) (hall : ∀ a, a ∈ alphabet)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    let p := SelectionBlock.chooseRows alphabet u scramble (gridSelection u W D)
    ((sampleRows p).length : ℝ) +
      (compileGrid u W D (choicesFor (scramble ++ sampleRows p))).length ≤ gridBudget m u W :=
  grid_length_of_overweight hu hW D _ scramble (gridSelection_overweight_chooseRows hu alphabet hall D scramble)

/-- Visit the fixed permutation alphabet at each interior depth. -/
noncomputable def greedyGridRows {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (scramble : List (Move m)) : Fin m → EvenWires :=
  SelectionBlock.chooseRows (univ : Finset EvenWires).toList u scramble (gridSelection u W D)

theorem greedyGridRows_budget {m u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    let p := greedyGridRows u W D scramble
    ((sampleRows p).length : ℝ) +
      (compileGrid u W D (choicesFor (scramble ++ sampleRows p))).length ≤ gridBudget m u W :=
  gridSelection_budget hu hW _ (fun a => mem_toList.mpr (mem_univ a)) D scramble

/-- These are exactly the settings produced by grouping actual columns by their masks. -/
def occupiedSettings {m : ℕ} (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : Finset (Finset (Fin (m + 1))) :=
  (cols.map (OneTurnStage.columnSetting rows choice)).toFinset

theorem occupiedSettings_complete {m : ℕ} (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (c : Fin (m + 1)) (hc : c ∈ cols) :
    OneTurnStage.columnSetting rows choice c ∈ occupiedSettings rows cols choice :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hc)

/-- Grouping the columns can omit unused masks from the sparse walk. -/
theorem occupiedSettings_card_le {m : ℕ} (i : Fin 61) (u : ℕ)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hw : rows.length ≤ substripWidth i u)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    (occupiedSettings rows cols choice).card ≤ 2 ^ (176 * u) +
      (OneTurnStage.heavyColumns rows cols (substripLimit i u) choice).length := by
  let patterns := OneTurnStage.sparsePatterns rows cols (substripLimit i u) choice
  have hsub : occupiedSettings rows cols choice ⊆ patterns.toFinset := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact List.mem_toFinset.mpr (OneTurnStage.sparsePatterns_complete _ _ _ _ _ hc)
  calc
    _ ≤ patterns.toFinset.card := card_le_card hsub
    _ ≤ patterns.length := List.toFinset_card_le patterns
    _ = _ + _ := OneTurnStage.sparsePatterns_length rows cols hr (substripLimit i u) choice
    _ ≤ _ := Nat.add_le_add_right (block_patterns_le i u rows.length hw) _

end Rubik.Cube.Slotnet61
