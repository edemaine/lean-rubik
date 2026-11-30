module

public import Rubik.OneTurnStageProjection
public import Rubik.SparseColumnWalk
public import Rubik.SparseRowPatterns
import Mathlib.Tactic

/-! Restrict the row walk of a one-turn stage to selected row settings.
The projected action is identical whenever all columns have a visited
setting. -/

@[expose] public section

namespace Rubik.Cube.OneTurnStage

def columnSetting {m : ℕ} (rows : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (col : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  rows.toFinset.filter (fun r => choice col r)

def heavyColumns {m : ℕ} (rows cols : List (Fin (m + 1))) (limit : ℕ)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : List (Fin (m + 1)) :=
  cols.filter fun col => decide (limit < (columnSetting rows choice col).card)

/-- Visit low-weight settings together and include the actual setting
of every column above the weight limit. -/
noncomputable def sparsePatterns {m : ℕ} (rows cols : List (Fin (m + 1))) (limit : ℕ)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : List (Finset (Fin (m + 1))) :=
  (SparseRowPatterns.patternsOn rows.toFinset limit).toList ++
    (heavyColumns rows cols limit choice).map (columnSetting rows choice)

theorem sparsePatterns_complete {m : ℕ} (rows cols : List (Fin (m + 1))) (limit : ℕ)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (col : Fin (m + 1)) (hc : col ∈ cols) :
    columnSetting rows choice col ∈ sparsePatterns rows cols limit choice := by
  unfold sparsePatterns
  by_cases h : limit < (columnSetting rows choice col).card
  · apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨col, List.mem_filter.mpr ⟨hc, decide_eq_true h⟩, rfl⟩
  · apply List.mem_append_left
    rw [Finset.mem_toList]
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (fun _ hi => (Finset.mem_filter.mp hi).1), Nat.le_of_not_gt h⟩

theorem sparsePatterns_length {m : ℕ} (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (limit : ℕ) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    (sparsePatterns rows cols limit choice).length =
      (SparseRowPatterns.patterns rows.length limit).card + (heavyColumns rows cols limit choice).length := by
  simp only [sparsePatterns, List.length_append, Finset.length_toList, List.length_map,
    SparseRowPatterns.patternsOn_card, SparseRowPatterns.patterns_card, List.toFinset_card_of_nodup hr]

def sparseStripWord {m : ℕ} (t : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (patterns : List (Finset (Fin (m + 1)))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    List (Move m) :=
  let setup := batchWord rows [] t.baseline
  setup ++ OneTurnStrip.sparseColumnWord inverse rows (fun r => batchWord [r] [] t.switch)
    t.columnAt (columnSetting rows choice) patterns cols ++ undo inverse setup

private theorem batch_rows_length_le {m : ℕ} (rows : List (Fin (m + 1)))
    (ref : List (Move 2)) (K : ℕ) (h : ref.length ≤ K) :
    (batchWord rows [] ref).length ≤ K * (rows.length + 1) := by
  rw [batchWord_length]
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_succ]
  have hcount (p : Move 2 → Bool) : ref.countP p ≤ K := List.countP_le_length.trans h
  exact add_le_add (hcount _) (Nat.mul_le_mul_right _ (hcount _)) |>.trans_eq (Nat.add_comm _ _)

theorem sparseStripWord_length_le {m : ℕ} (t : OneTurnStage)
    (rows cols : List (Fin (m + 1))) (patterns : List (Finset (Fin (m + 1))))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (B K : ℕ) (hB : t.baseline.length ≤ B) (hK : t.switch.length ≤ K) :
    (t.sparseStripWord rows cols patterns choice).length ≤
      cols.length + 2 * (B * (rows.length + 1)) +
        patterns.length * (2 * (rows.length * (K * 2))) := by
  have hbase := batch_rows_length_le rows t.baseline B hB
  have hwalk := OneTurnStrip.sparseColumnWord_length_le inverse rows
    (fun r => batchWord [r] [] t.switch) t.columnAt (columnSetting rows choice)
    patterns cols (K * 2) (fun r _ => batch_rows_length_le [r] t.switch K hK)
  simp only [sparseStripWord, List.length_append, undo_length]
  omega

private theorem patternSetup_eq_switches {m : ℕ} (rows : List (Fin (m + 1)))
    (switch : Fin (m + 1) → List (Move m)) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (col : Fin (m + 1)) :
    OneTurnStrip.patternSetup rows switch (columnSetting rows choice col) =
      OneTurnStrip.selectedSwitches switch choice col rows := by
  apply List.flatMap_congr
  intro r hr
  have hmem : r ∈ columnSetting rows choice col ↔ choice col r = true := by
    simp [columnSetting, hr]
  cases h : choice col r <;> simp [hmem, h]

/-- The ordinary and sparse walks agree on every two-depth projection. -/
theorem sparseStripWord_projection {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (t : OneTurnStage) (rows cols : List (Fin (m + 1)))
    (hc : cols.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols)
    (hdis : List.Disjoint rows cols)
    (hidle : eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
    (patterns : List (Finset (Fin (m + 1)))) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (hcomplete : ∀ c ∈ cols, columnSetting rows choice c ∈ patterns) :
    eval (projectTurn (instantiateDepth d e)) (t.sparseStripWord rows cols patterns choice) =
      eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) := by
  let f := instantiateDepth d e
  let switch (r : Fin (m + 1)) := batchWord [r] [] t.switch
  suffices hwalk :
      eval (projectTurn f) (OneTurnStrip.sparseColumnWord inverse rows switch t.columnAt
        (columnSetting rows choice) patterns cols) =
      eval (projectTurn f) (OneTurnStrip.columnWord inverse switch t.columnAt choice rows cols) by
    simp only [sparseStripWord, stripWord, OneTurnStrip.stripWord, eval_append]
    rw [hwalk]
  have hsingle (col : Fin (m + 1)) (hother : ∀ c ∈ cols, c ≠ col →
      projectTurn f (t.columnAt c) = 1) :
      eval (projectTurn f) (OneTurnStrip.sparseColumnWord inverse rows switch t.columnAt
        (columnSetting rows choice) patterns cols) =
      eval (projectTurn f) (OneTurnStrip.columnWord inverse switch t.columnAt choice rows cols) := by
    rw [OneTurnStrip.eval_sparseColumnWord (projectTurn f) inverse (projectTurn_inverse f)
        rows switch t.columnAt (columnSetting rows choice) patterns cols col hc hother,
      OneTurnStrip.eval_columnWord (projectTurn f) inverse (projectTurn_inverse f)
        switch t.columnAt choice col rows cols hc hother,
      patternSetup_eq_switches]
    by_cases h : col ∈ cols
    · simp [h, hcomplete col h]
    · simp [h]
  by_cases hd : d ∈ rows
  · apply hsingle e
    intro c hmem hce
    exact Projection.project_column_other (d := d) (e := e) (c := c)
      (fun h => hc0 (h ▸ hmem)) (fun h => hdis hd (h ▸ hmem)) hce t
  by_cases he : e ∈ rows
  · apply hsingle d
    intro c hmem hcd
    exact Projection.project_column_other (d := d) (e := e) (c := c)
      (fun h => hc0 (h ▸ hmem)) hcd (fun h => hdis he (h ▸ hmem)) t
  have hs (r : Fin (m + 1)) (hmem : r ∈ rows) : eval (projectTurn f) (switch r) = 1 := by
    have h0 : 0 ∉ [r] := by
      simpa using fun h : 0 = r => hr0 (h.symm ▸ hmem)
    have hrd : d ≠ r := fun h => hd (h ▸ hmem)
    have hre : e ≠ r := fun h => he (h ▸ hmem)
    change eval (projectTurn (instantiateDepth d e)) (batchWord [r] [] t.switch) = 1
    rw [project_batchWord hd0 he0 hne [r] [] (by simp) (by simp) h0 (by simp)]
    simpa [restrictDepths, instantiateDepth, hrd, hre] using hidle
  obtain ⟨a, ha, haeval⟩ := OneTurnStrip.eval_sparse_idleRows
    (projectTurn f) inverse (projectTurn_inverse f) rows switch t.columnAt
    (columnSetting rows choice) patterns cols hcomplete hs
  obtain ⟨b, hb, hbeval⟩ := OneTurnStrip.eval_idleRows
    (projectTurn f) inverse (projectTurn_inverse f) switch t.columnAt choice rows cols hs
  rw [haeval, hbeval]
  apply Equiv.ext
  intro s
  have hf := instantiateDepth_injective hd0 he0 hne
  apply mapSticker_injective f rfl hf
  rw [mapSticker_projectWord f rfl hf, mapSticker_projectWord f rfl hf]
  change eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 a)
      (mapSticker f rfl s) =
    eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 b) (mapSticker f rfl s)
  rw [eval_layerWord _ _ _ _ (ha.nodup_iff.mpr hc), eval_layerWord _ _ _ _ (hb.nodup_iff.mpr hc)]
  simp only [ha.mem_iff, hb.mem_iff]

end Rubik.Cube.OneTurnStage
