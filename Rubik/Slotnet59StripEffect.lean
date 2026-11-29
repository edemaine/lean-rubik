module

public import Rubik.DepthProjection
public import Rubik.Slotnet59Idle
public import Rubik.Slotnet59Plan
import Rubik.BatchUndo
import Mathlib.Tactic

/-! In a strip with disjoint row and column depths, the shared row walk
induces the selected option on each targeted orbit. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

private theorem reference_depths (t : OneTurnStage) (ht : t ∈ stages) :
    t.column.2.1.1 = 2 ∧
      (∀ u ∈ t.baseline, u.2.1.1 ≠ 2) ∧ (∀ u ∈ t.switch, u.2.1.1 ≠ 2) := by
  have h := reference_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1.1.1.1.1,
    fun u hu => by simpa using List.all_eq_true.mp h.1.1.1.1.2 u hu,
    fun u hu => by simpa using List.all_eq_true.mp h.1.1.1.2 u hu⟩

private theorem batchWord_no_column {m : ℕ} (rows cols : List (Fin (m + 1)))
    (word : List (Move 2)) (h : ∀ u ∈ word, u.2.1.1 ≠ 2) :
    batchWord rows cols word = batchWord rows [] word := by
  apply List.flatMap_congr
  intro u hu
  rcases u with ⟨a, ⟨d, s⟩, q⟩
  have hd := h _ hu
  fin_cases d
  · rfl
  · rfl
  · exact (hd rfl).elim

private theorem reference_word (t : OneTurnStage) (ht : t ∈ stages) (b : Bool) :
    eval permutation (batchWord [1] [2] (t.word b)) =
      let setup := eval permutation (batchWord [1] [] (t.rowState b))
      setup⁻¹ * permutation t.column * setup := by
  have ⟨hcol, hbase, hswitch⟩ := reference_depths t ht
  have hrows : ∀ u ∈ t.rowState b, u.2.1.1 ≠ 2 := by
    cases b <;> simp only [OneTurnStage.rowState, Bool.false_eq_true, ite_false, ite_true]
    · exact hbase
    · intro u hu
      exact (List.mem_append.mp hu).elim (hbase u) (hswitch u)
  simp only [OneTurnStage.word, batchWord, List.flatMap_append, eval_append]
  change eval permutation (batchWord [1] [2] (undo inverse (t.rowState b))) *
    (eval permutation (batchWord [1] [2] [t.column]) *
      eval permutation (batchWord [1] [2] (t.rowState b))) = _
  rw [eval_batchWord_undo [1] [2] (by simp) (by simp), batchWord_no_column _ _ _ hrows]
  have hletter : batchWord [1] [2] [t.column] = [t.column] := by
    rcases hc : t.column with ⟨a, ⟨d, s⟩, q⟩
    simp only [hc] at hcol
    subst d
    rfl
  rw [hletter, eval_singleton, mul_assoc]
  rfl

private theorem project_column {m : ℕ} {d e : Fin (m + 1)} (hd : d ≠ 0)
    (he : e ≠ 0) (hne : d ≠ e) (t : OneTurnStage) (ht : t ∈ stages) :
    projectTurn (instantiateDepth d e) (t.columnAt e) = permutation t.column := by
  have heq : t.columnAt e = mapMove (instantiateDepth d e) t.column := by
    unfold OneTurnStage.columnAt mapMove mapCoord
    rw [(reference_depths t ht).1]
    rfl
  rw [heq, projectTurn_mapMove _ (instantiateDepth_injective hd he hne)]

private theorem project_column_other {m : ℕ} {d e c : Fin (m + 1)}
    (hc0 : c ≠ 0) (hcd : c ≠ d) (hce : c ≠ e) (t : OneTurnStage) :
    projectTurn (instantiateDepth d e) (t.columnAt c) = 1 := by
  unfold projectTurn
  apply dite_eq_right
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hc0 hi.symm
  · exact hcd hi.symm
  · exact hce hi.symm

private theorem active_switch {R M G : Type*} [Group G] [DecidableEq R]
    (move : M → G) (switch : R → List M) (choice : R → Bool) (rows : List R) (row : R)
    (hn : rows.Nodup) (hidle : ∀ r ∈ rows, r ≠ row → eval move (switch r) = 1) :
    eval move (rows.flatMap fun r => if choice r then switch r else []) =
      if row ∈ rows ∧ choice row = true then eval move (switch row) else 1 := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.flatMap_cons, eval_append]
    have ht := ih (List.nodup_cons.mp hn).2 (fun r' hr' => hidle r' (List.mem_cons_of_mem r hr'))
    by_cases hr : r = row
    · subst r
      have hn' := (List.nodup_cons.mp hn).1
      cases h : choice row <;> simp [ht, h, hn']
    · cases choice r <;> simp [ht, Ne.symm hr, hidle r List.mem_cons_self hr]

/-- On a pair with one depth in the row set and one in the column set, the
entire row walk has the reference action of the chosen single-row option. -/
theorem project_strip_active {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) =
      eval permutation (batchWord [1] [2] (t.word (choice e d))) := by
  have hne : d ≠ e := fun h => hdis hd (h ▸ he : d ∈ cols)
  have hd0 : d ≠ 0 := fun h => hr0 (h ▸ hd)
  have he0 : e ≠ 0 := fun h => hc0 (h ▸ he)
  have hnrow : e ∉ rows := fun h => hdis h he
  have hncol : d ∉ cols := hdis hd
  let f := instantiateDepth d e
  have hrows : restrictDepths d e rows = [1] := by
    simp [restrictDepths, instantiateDepth, hd, hnrow]
  have hrow (r : Fin (m + 1)) (hm : r ∈ rows) :
      eval (projectTurn f) (batchWord [r] [] t.switch) =
        if r = d then eval permutation (batchWord [1] [] t.switch) else 1 := by
    rw [project_batchWord hd0 he0 hne [r] [] (by simp) (by simp)
      (by simpa using fun h : 0 = r => hr0 (h.symm ▸ hm)) (by simp)]
    have hne' : e ≠ r := fun h => hnrow (h ▸ hm)
    by_cases hrd : r = d
    · subst r
      simp [restrictDepths, instantiateDepth, hne.symm]
    · simp [restrictDepths, instantiateDepth, hrd, Ne.symm hrd, hne', (reference_idle t ht).2]
  have hrest (c : Fin (m + 1)) (hm : c ∈ cols) (hn : c ≠ e) :
      projectTurn f (t.columnAt c) = 1 :=
    project_column_other (d := d) (e := e)
      (fun h => hc0 (h ▸ hm)) (fun h => hncol (h ▸ hm)) hn t
  unfold OneTurnStage.stripWord
  rw [OneTurnStrip.eval_stripWord _ _ (projectTurn_inverse f) _ _ _ _ e _ _ hc hrest]
  rw [ite_eq_left he, project_column hd0 he0 hne t ht, reference_word t ht]
  have hs := active_switch (projectTurn f) (fun r => batchWord [r] [] t.switch)
    (choice e) rows d hr (fun r hm hn => by rw [hrow r hm, ite_eq_right hn])
  simp only [OneTurnStrip.selectedSwitches, eval_append, hs, hd, true_and, hrow d hd, ite_true]
  rw [project_batchWord hd0 he0 hne rows [] hr (by simp) hr0 (by simp)]
  rw [hrows]
  cases choice e d <;>
    simp [restrictDepths, OneTurnStage.rowState, batchWord, eval_append]

/-- On the targeted chirality the wide strip implements the selected wire option. -/
theorem strip_selected {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin 24) :
    eval permutation (t.stripWord rows cols choice) (speffz e d i) =
      speffz e d (t.wirePerm (choice e d) i) := by
  have hne : d ≠ e := fun h => hdis hd (h ▸ he : d ∈ cols)
  have hd0 : d ≠ 0 := fun h => hr0 (h ▸ hd)
  have he0 : e ≠ 0 := fun h => hc0 (h ▸ he)
  have hm (j : Fin 24) :
      mapSticker (instantiateDepth d e) rfl (speffz 2 1 j) = speffz e d j := by
    fin_cases j <;> rfl
  rw [← hm, ← mapSticker_projectWord _ rfl (instantiateDepth_injective hd0 he0 hne),
    project_strip_active rows cols hr hc hr0 hc0 hdis hd he t ht choice,
    t.reference_action (reference_selected t ht), hm]

private theorem opposite_outside (i : Fin 24) :
    OneTurnStage.inSelectedOrbit (speffz (m := 2) 1 2 i) = false := by
  fin_cases i <;> decide

/-- The opposite chirality at the same two depths sees only the column turn. -/
theorem strip_opposite {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin 24) :
    eval permutation (t.stripWord rows cols choice) (speffz d e i) =
      permutation (t.columnAt e) (speffz d e i) := by
  have hne : d ≠ e := fun h => hdis hd (h ▸ he : d ∈ cols)
  have hd0 : d ≠ 0 := fun h => hr0 (h ▸ hd)
  have he0 : e ≠ 0 := fun h => hc0 (h ▸ he)
  have hf := instantiateDepth_injective hd0 he0 hne
  rw [← mapSpeffz, ← mapSticker_projectWord _ rfl hf,
    project_strip_active rows cols hr hc hr0 hc0 hdis hd he t ht choice,
    t.outside_action _ (reference_outside t ht _) _ (opposite_outside i),
    ← project_column hd0 he0 hne t ht, mapSticker_projectTurn _ rfl hf]

/-- If neither reference depth is a column of this strip, the row walk closes
without moving any of the corresponding stickers. -/
theorem project_strip_no_columns {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hc : cols.Nodup) (hc0 : 0 ∉ cols)
    (hd : d ∉ cols) (he : e ∉ cols)
    (t : OneTurnStage) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) = 1 := by
  let f := instantiateDepth d e
  have hrest (c : Fin (m + 1)) (hm : c ∈ cols) (_ : c ≠ e) : projectTurn f (t.columnAt c) = 1 :=
    project_column_other (d := d) (e := e)
      (fun h => hc0 (h ▸ hm)) (fun h => hd (h ▸ hm)) (fun h => he (h ▸ hm)) t
  unfold OneTurnStage.stripWord
  rw [OneTurnStrip.eval_stripWord _ _ (projectTurn_inverse f) _ _ _ _ e _ _ hc hrest,
    ite_eq_right he]

/-- An orbit with no row depth in the strip receives the plain column block. -/
theorem project_strip_no_rows {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hd : d ∉ rows) (he : e ∉ rows)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) =
      eval (projectTurn (instantiateDepth d e)) (cols.map t.columnAt) := by
  let f := instantiateDepth d e
  have hsetup : eval (projectTurn f) (batchWord rows [] t.baseline) = 1 := by
    rw [project_batchWord hd0 he0 hne rows [] hr (by simp) hr0 (by simp)]
    simpa [restrictDepths, instantiateDepth, hd, he] using (reference_idle t ht).1
  have hswitch (r : Fin (m + 1)) (hm : r ∈ rows) :
      eval (projectTurn f) (batchWord [r] [] t.switch) = 1 := by
    rw [project_batchWord hd0 he0 hne [r] [] (by simp) (by simp)
      (by simpa using fun h : 0 = r => hr0 (h.symm ▸ hm)) (by simp)]
    have hd' : d ≠ r := fun h => hd (h ▸ hm)
    have he' : e ≠ r := fun h => he (h ▸ hm)
    simpa [restrictDepths, instantiateDepth, hd', he'] using (reference_idle t ht).2
  obtain ⟨order, horder, hwalk⟩ := OneTurnStrip.eval_idleRows (projectTurn f) inverse
    (projectTurn_inverse f) (fun r => batchWord [r] [] t.switch) t.columnAt choice rows cols hswitch
  simp only [OneTurnStage.stripWord, OneTurnStrip.stripWord, eval_append]
  rw [eval_undo _ _ (projectTurn_inverse f), hsetup, hwalk, inv_one, one_mul, mul_one]
  apply Equiv.ext
  intro s
  have hi := instantiateDepth_injective hd0 he0 hne
  have hf0 : f 0 = 0 := rfl
  apply mapSticker_injective f hf0 hi
  rw [mapSticker_projectWord f hf0 hi, mapSticker_projectWord f hf0 hi]
  change eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 order)
      (mapSticker f hf0 s) =
    eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 cols) (mapSticker f hf0 s)
  rw [eval_layerWord _ _ _ _ (horder.nodup_iff.mpr hc), eval_layerWord _ _ _ _ hc]
  simp only [horder.mem_iff]

end Rubik.Cube.Slotnet59
