module

public import Rubik.GroupedColumnWalk
public import Rubik.Slotnet61GridSelection
import Mathlib.Tactic

/-! Use grouped column records in each sub-strip. Sorting changes only the
order of commuting column turns within a setting. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open OneTurnStrip SlotnetColumnFrame

abbrev Groups (m : ℕ) := List (Finset (Fin (m + 1)) × List (Fin (m + 1)))

variable {m : ℕ}

private theorem columnAt_perm (t : OneTurnStage) (a b : List (Fin (m + 1)))
    (ha : a.Nodup) (hp : a.Perm b) :
    eval permutation (a.map t.columnAt) = eval permutation (b.map t.columnAt) := by
  apply Equiv.ext
  intro s
  change eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 a) s =
    eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 b) s
  rw [eval_layerWord _ _ _ _ ha, eval_layerWord _ _ _ _ (hp.nodup_iff.mp ha)]
  simp only [hp.mem_iff]

def groupedStripWord (t : OneTurnStage) (rows : List (Fin (m + 1))) (groups : Groups m) :
    List (Move m) :=
  let baseline := batchWord rows [] t.baseline
  baseline ++ groupedColumnWord inverse rows (fun r => batchWord [r] [] t.switch)
    t.columnAt groups ++ undo inverse baseline

theorem groupedStripWord_spec (t : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (groups : Groups m)
    (hcols : cols.Nodup) (h : ColumnGroups (OneTurnStage.columnSetting rows choice) cols groups)
    (hnonempty : ∀ g ∈ groups, g.2 ≠ []) (cutoff : ℕ) :
    eval permutation (groupedStripWord t rows groups) =
      eval permutation (t.sparseStripWord rows cols (groups.map Prod.fst) choice) ∧
    (groupedStripWord t rows groups).length ≤
      (t.sparseStripWord rows cols (OneTurnStage.sparsePatterns rows cols cutoff choice) choice).length := by
  constructor
  · simp only [groupedStripWord, OneTurnStage.sparseStripWord, eval_append]
    rw [groupedColumnWord_eval _ _ _ _ _ _ _ _ hcols h (columnAt_perm t)]
  · simp only [groupedStripWord, OneTurnStage.sparseStripWord, List.length_append]
    have hle := groupedColumnWord_length_le_sparse inverse rows
      (fun r => batchWord [r] [] t.switch) t.columnAt _ _ _ h _
      (fun c hc => OneTurnStage.sparsePatterns_complete rows cols cutoff choice c hc) hnonempty
    omega

def groupedFramedBlocks (t : OneTurnStage) (groups : List (Fin (m + 1)) → Groups m) :
    ℕ → List (List (Fin (m + 1))) → List (Move m)
  | _, [] => []
  | j, b :: bs => groupedStripWord (framedStage t j) b (groups b) ++
      groupedFramedBlocks t groups (j + 1) bs

private theorem groupedFramedBlocks_spec (t : OneTurnStage) (cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (groups : List (Fin (m + 1)) → Groups m)
    (j : ℕ) (blocks : List (List (Fin (m + 1)))) (hcols : cols.Nodup)
    (h : ∀ b ∈ blocks, ColumnGroups (OneTurnStage.columnSetting b choice) cols (groups b) ∧
      ∀ g ∈ groups b, g.2 ≠ []) (cutoff : ℕ) :
    eval permutation (groupedFramedBlocks t groups j blocks) =
      eval permutation (t.framedBlocks cols choice (fun b => (groups b).map Prod.fst) j blocks) ∧
    (groupedFramedBlocks t groups j blocks).length ≤
      (t.framedBlocks cols choice (fun b => OneTurnStage.sparsePatterns b cols cutoff choice) j blocks).length := by
  induction blocks generalizing j with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons b bs ih =>
    obtain ⟨hb, hne⟩ := h b List.mem_cons_self
    obtain ⟨hB, hBl⟩ := groupedStripWord_spec (framedStage t j) b cols choice (groups b) hcols hb hne cutoff
    obtain ⟨hs, hsl⟩ := ih (j + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    constructor
    · simp only [groupedFramedBlocks, OneTurnStage.framedBlocks, eval_append, hB, hs]
    · simpa only [groupedFramedBlocks, OneTurnStage.framedBlocks, List.length_append] using
        Nat.add_le_add hBl hsl

def groupedStage (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1)))
    (groups : List (Fin (m + 1)) → Groups m) : List (Move m) :=
  let blocks := RowChunks.chunks (substripWidth i u) rows
  groupedFramedBlocks (stageAt i) groups 0 blocks ++
    (List.replicate (OneTurnStage.padding blocks.length) (cols.map (stageAt i).columnAt)).flatten

/-- Replacing column searches with grouped emission keeps the stage action
and can only save moves. -/
theorem groupedStage_spec (hm : 2 ≤ m) (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (groups : List (Fin (m + 1)) → Groups m)
    (h : ∀ b ∈ RowChunks.chunks (substripWidth i u) rows,
      ColumnGroups (OneTurnStage.columnSetting b choice) cols (groups b) ∧
        ∀ g ∈ groups b, g.2 ≠ []) :
    eval permutation (groupedStage i u rows cols groups) =
      eval permutation (compileStage i u rows cols choice) ∧
    (groupedStage i u rows cols groups).length ≤ (compileStage i u rows cols choice).length := by
  let blocks := RowChunks.chunks (substripWidth i u) rows
  let patterns := fun b => (groups b).map Prod.fst
  let t := stageAt i
  obtain ⟨he, hl⟩ := groupedFramedBlocks_spec t cols choice groups 0 blocks hc h (substripLimit i u)
  constructor
  · rw [compileStage_action hm i hu rows cols hr hc hr0 hc0 hdis choice]
    have hact := OneTurnStage.substripWord_action hm t (physicalStages_checked _ (stageAt_mem i))
      (physical_column_form _ (stageAt_mem i)) (physical_reference_idle _ (stageAt_mem i))
      rows cols hr hc hr0 hc0 hdis choice patterns blocks
      (RowChunks.chunks_flatten _ (substripWidth_pos i hu) rows)
      (fun b hb => (RowChunks.mem_chunks _ _ _ hb).1.nodup hr)
      (by
        intro b hb c hcol
        have hG := (h b hb).1
        obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp (hG.covers.mem_iff.mpr hcol)
        exact (hG.same g hg c hcg).symm ▸ List.mem_map_of_mem hg)
    rw [← hact]
    simp only [groupedStage, OneTurnStage.substripWord, eval_append]
    rw [he]
  · simp only [groupedStage, compileStage, OneTurnStage.substripWord, List.length_append]
    exact Nat.add_le_add_right hl _

abbrev GridGroups (m : ℕ) :=
  Fin 61 → List (Fin (m + 1)) → List (Fin (m + 1)) → List (Fin (m + 1)) → Groups m

open Slotnet59 in
noncomputable def groupedGrid (u W : ℕ) (D : Finset (Fin m)) (groups : GridGroups m) : List (Move m) :=
  (partitionStrips D W).flatMap fun (rows, cols) =>
    physicalStages.flatMap fun stage =>
      groupedStage (stageNumber stage) u rows cols (groups (stageNumber stage) rows cols)

open Slotnet59 in
theorem groupedGrid_spec (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (groups : GridGroups m)
    (hg : ∀ pair ∈ partitionStrips D W, ∀ i : Fin 61,
      ∀ b ∈ RowChunks.chunks (substripWidth i u) pair.1,
        ColumnGroups (OneTurnStage.columnSetting b (choice (stageAt i))) pair.2 (groups i pair.1 pair.2 b) ∧
        ∀ g ∈ groups i pair.1 pair.2 b, g.2 ≠ []) :
    eval permutation (groupedGrid u W D groups) = eval permutation (compileGrid u W D choice) ∧
    (groupedGrid u W D groups).length ≤ (compileGrid u W D choice).length := by
  have h (pair : List (Fin (m + 1)) × List (Fin (m + 1))) (hp : pair ∈ partitionStrips D W)
      (t : OneTurnStage) (ht : t ∈ physicalStages) :
      let i := stageNumber t
      let g := groupedStage i u pair.1 pair.2 (groups i pair.1 pair.2)
      let c := compileStage i u pair.1 pair.2 (choice t)
      eval permutation g = eval permutation c ∧ g.length ≤ c.length := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    let S := stripRowsWithin D W k
    let rows := depthList S
    let cols := depthList (D \ S)
    have hdis := OneTurnSchedule.disjoint_depths S (D \ S) Finset.disjoint_sdiff
    have hs := groupedStage_spec hm (stageNumber t) hu rows cols (depthList_nodup S)
      (depthList_nodup (D \ S)) (depthList_nonzero S) (depthList_nonzero (D \ S)) hdis
      (choice t) (groups (stageNumber t) rows cols) (by
        intro b hb
        have hG := hg (rows, cols) (List.mem_map.mpr ⟨k, hk, rfl⟩) (stageNumber t) b hb
        simpa only [stageAt_stageNumber t ht] using hG)
    exact hs
  constructor
  · unfold groupedGrid compileGrid
    apply OneTurnSchedule.eval_flatMap_congr
    intro pair hp
    cases pair
    unfold compileStrip
    apply OneTurnSchedule.eval_flatMap_congr
    intro t ht
    exact (h _ hp t ht).1
  · unfold groupedGrid compileGrid
    simp only [List.length_flatMap]
    apply List.sum_le_sum
    intro pair hp
    cases pair
    unfold compileStrip
    simp only [List.length_flatMap]
    apply List.sum_le_sum
    intro t ht
    exact (h _ hp t ht).2

end Rubik.Cube.Slotnet61
