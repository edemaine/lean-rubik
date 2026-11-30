module

public import Rubik.GroupedColumnWalk
public import Rubik.Slotnet61GridSelection
public import CslibFrontier.Algorithms.WordRAM.RadixSort.Model
import Mathlib.Tactic

/-! Use grouped column records in each sub-strip. Sorting changes only the
order of commuting column turns within a setting. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open OneTurnStrip SlotnetColumnFrame

abbrev Groups (m : ℕ) := List (Finset (Fin (m + 1)) × List (Fin (m + 1)))

variable {m : ℕ}

abbrev RowSetting (rows : List (Fin (m + 1))) :=
  {s : Finset (Fin (m + 1)) // s ⊆ rows.toFinset}

def maskKey (rows : List (Fin (m + 1))) (s : RowSetting rows) : ℕ :=
  (BitVec.ofBoolListLE (rows.map fun r => decide (r ∈ s.val))).toNat

theorem maskKey_lt (rows : List (Fin (m + 1))) (s : RowSetting rows) :
    maskKey rows s < 2 ^ rows.length := by
  simpa only [maskKey, List.length_map] using
    (BitVec.ofBoolListLE (rows.map fun r => decide (r ∈ s.val))).isLt

theorem maskKey_bit (rows : List (Fin (m + 1))) (s : RowSetting rows)
    (i : ℕ) (hi : i < rows.length) :
    (maskKey rows s).testBit i = decide (rows[i] ∈ s.val) := by
  change (BitVec.ofBoolListLE (rows.map fun r => decide (r ∈ s.val))).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem maskKey_injective (rows : List (Fin (m + 1))) : Function.Injective (maskKey rows) := by
  intro a b he
  apply Subtype.ext
  ext r
  by_cases h : r ∈ rows
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
    have ht := congrArg (fun n : ℕ => n.testBit i) he
    rw [maskKey_bit rows a i hi, maskKey_bit rows b i hi] at ht
    exact ⟨fun ha => of_decide_eq_true (ht.symm.trans (decide_eq_true ha)),
      fun hb => of_decide_eq_true (ht.trans (decide_eq_true hb))⟩
  · have ha : r ∉ a.val := fun h' => h (List.mem_toFinset.mp (a.property h'))
    have hb : r ∉ b.val := fun h' => h (List.mem_toFinset.mp (b.property h'))
    simp only [ha, hb]

def columnMask (rows : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (c : Fin (m + 1)) : RowSetting rows :=
  ⟨OneTurnStage.columnSetting rows choice c, Finset.filter_subset _ _⟩

def groupsFromSorted (rows : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (sorted : List (Fin (m + 1))) : Groups m :=
  (runs (columnMask rows choice) sorted).map fun (mask, cs) => (mask.val, cs)

theorem groupsFromSorted_spec (rows cols sorted : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (hp : sorted.Perm cols)
    (hs : sorted.Pairwise fun a b => maskKey rows (columnMask rows choice a) ≤
      maskKey rows (columnMask rows choice b)) :
    ColumnGroups (OneTurnStage.columnSetting rows choice) cols (groupsFromSorted rows choice sorted) ∧
      ∀ g ∈ groupsFromSorted rows choice sorted, g.2 ≠ [] := by
  let key := columnMask rows choice
  have h := runs_valid key (maskKey rows) (maskKey_injective rows) sorted hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [groupsFromSorted, List.map_map]
    change List.Nodup (List.map (Subtype.val ∘ Prod.fst) (runs key sorted))
    rw [← List.map_map]
    exact h.distinct.map Subtype.val_injective
  · simp only [groupsFromSorted, List.flatMap_map]
    exact h.covers.trans hp
  · intro g hg c hc
    obtain ⟨bucket, hb, rfl⟩ := List.mem_map.mp hg
    exact congrArg Subtype.val (h.same _ hb c hc)
  · intro g hg
    obtain ⟨bucket, hb, rfl⟩ := List.mem_map.mp hg
    exact runs_nonempty key sorted bucket hb

open Cslib.Algorithms.WordRAM in
def radixGroups (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    Groups m :=
  let records := cols.map fun c => c.val + (m + 1) * maskKey rows (columnMask rows choice c)
  let bits := rows.length + (m + 1).log2 + 1
  let sorted := (RadixSort.passes bits records).map fun k => (⟨k % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1))
  groupsFromSorted rows choice sorted

open Cslib.Algorithms.WordRAM in
theorem radixGroups_spec (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    ColumnGroups (OneTurnStage.columnSetting rows choice) cols (radixGroups rows cols choice) ∧
      ∀ g ∈ radixGroups rows cols choice, g.2 ≠ [] := by
  let key (c : Fin (m + 1)) := maskKey rows (columnMask rows choice c)
  let record (c : Fin (m + 1)) := c.val + (m + 1) * key c
  let decode (k : ℕ) : Fin (m + 1) := ⟨k % (m + 1), Nat.mod_lt _ (by omega)⟩
  let bits := rows.length + (m + 1).log2 + 1
  have hword (c : Fin (m + 1)) : record c < 2 ^ bits := by
    have hk := maskKey_lt rows (columnMask rows choice c)
    have hm : m + 1 < 2 ^ ((m + 1).log2 + 1) :=
      (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    calc
      _ < (m + 1) * (key c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        dsimp [record]
        have := c.isLt
        omega
      _ ≤ 2 ^ ((m + 1).log2 + 1) * 2 ^ rows.length :=
        Nat.mul_le_mul hm.le (Nat.succ_le_of_lt hk)
      _ = _ := by rw [← pow_add]; congr 1; dsimp [bits]; omega
  have hdecode (c : Fin (m + 1)) : decode (record c) = c := by
    apply Fin.ext
    change (c.val + (m + 1) * key c) % (m + 1) = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  have hdiv (c : Fin (m + 1)) : record c / (m + 1) = key c := by
    change (c.val + (m + 1) * key c) / (m + 1) = _
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  obtain ⟨hp, hs⟩ := RadixSort.passes_correct bits (cols.map record) (by
    intro v hv
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
    exact hword c)
  unfold radixGroups
  change ColumnGroups (OneTurnStage.columnSetting rows choice) cols
      (groupsFromSorted rows choice ((RadixSort.passes bits (cols.map record)).map decode)) ∧ _
  apply groupsFromSorted_spec rows cols _ choice
  · have hperm := hp.map decode
    rwa [List.map_map, show decode ∘ record = id from funext hdecode, List.map_id] at hperm
  · have hmask (v : ℕ) (hv : v ∈ RadixSort.passes bits (cols.map record)) :
        key (decode v) = v / (m + 1) := by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hv)
      rw [hdecode, hdiv]
    have hs' : (RadixSort.passes bits (cols.map record)).Pairwise
        (fun a b => key (decode a) ≤ key (decode b)) := hs.imp_of_mem (by
      intro a b ha hb hab
      rw [hmask a ha, hmask b hb]
      exact Nat.div_le_div_right hab)
    exact hs'.map decode (fun _ _ h => h)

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

/-- Sort the packed masks and emit only their occupied settings on each sub-strip. -/
noncomputable def radixGrid (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  groupedGrid u W D (fun i _ cols block => radixGroups block cols (choice (stageAt i)))

theorem radixGrid_spec (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (radixGrid u W D choice) = eval permutation (compileGrid u W D choice) ∧
    (radixGrid u W D choice).length ≤ (compileGrid u W D choice).length :=
  groupedGrid_spec hm hu W D choice _ (fun pair _ i b _ =>
    radixGroups_spec b pair.2 (choice (stageAt i)))

end Rubik.Cube.Slotnet61
