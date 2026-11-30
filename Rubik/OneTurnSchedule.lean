module

public import Rubik.OneTurnStageProjection
public import Rubik.Slotnet59Pairs
public import Rubik.CenterGrid
public import Rubik.CenterQuadratic
public import Rubik.Exceptional
import Mathlib.Tactic

/-! Correctness of a strip program for a checked one-turn schedule. -/

@[expose] public section

namespace Rubik.Cube

structure OneTurnSchedule where
  stages : List OneTurnStage
  checked : ∀ t ∈ stages, t.checkReference = true
  idle : ∀ t ∈ stages, eval permutation (batchWord (m := 2) [] [] t.baseline) = 1 ∧
    eval permutation (batchWord (m := 2) [] [] t.switch) = 1
  cancelReference : eval permutation (stages.map OneTurnStage.column) = 1
  cancelOver : ∀ (m : ℕ) (cols : List (Fin (m + 1))), cols.Nodup →
    eval permutation (stages.flatMap fun t => cols.map t.columnAt) = 1

namespace OneTurnSchedule

open OneTurnStage.Projection Slotnet59

variable (schedule : OneTurnSchedule)

private theorem selected (t : OneTurnStage) (ht : t ∈ schedule.stages) :
    t.checkSelected = true := by
  have h := schedule.checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  exact h.1.1.2

private theorem outside (t : OneTurnStage) (ht : t ∈ schedule.stages) (b : Bool) :
    t.checkOutside b = true := by
  have h := schedule.checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  cases b
  · exact h.1.2
  · exact h.2

private theorem strip_selected {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (t : OneTurnStage) (ht : t ∈ schedule.stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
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
    project_strip_active_checked rows cols hr hc hr0 hc0 hdis hd he t
      (schedule.checked t ht) (schedule.idle t ht).2 choice,
    t.reference_action (schedule.selected t ht), hm]

/-- The physical words for a single strip. -/
def runStrip {m : ℕ} (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  schedule.stages.flatMap fun t => t.stripWord rows cols (choice t)

private theorem execute_append {m : ℕ} (u v : List (Move m)) (q : State m) :
    execute (u ++ v) q = execute v (execute u q) :=
  (centerGrid m faceIndex).execute_append u v q

theorem runStrip_selected {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (q : State m) :
    faceIndex ∘ orbitColor e d (execute (schedule.runStrip rows cols choice) q) =
      eval id (schedule.stages.map fun t => colorOption t (choice t e d)) (faceIndex ∘ orbitColor e d q) := by
  have hstage (t : OneTurnStage) (ht : t ∈ schedule.stages) (a : State m) :
      faceIndex ∘ orbitColor e d (execute (t.stripWord rows cols (choice t)) a) =
        colorOption t (choice t e d) (faceIndex ∘ orbitColor e d a) := by
    rw [colorOption_action]
    funext i
    have happ := schedule.strip_selected rows cols hr hc hr0 hc0 hdis hd he t ht (choice t)
      ((t.wirePerm (choice t e d)).symm i)
    rw [Equiv.apply_symm_apply] at happ
    have hb := (Equiv.symm_apply_eq _).mpr happ.symm
    change faceIndex (a ((eval permutation (t.stripWord rows cols (choice t))).symm
        (speffz e d i))) =
      faceIndex (a (speffz e d ((t.wirePerm (choice t e d)).symm i)))
    rw [hb]
  have hg (ts : List OneTurnStage) (hsub : ∀ t ∈ ts, t ∈ schedule.stages) (a : State m) :
      faceIndex ∘ orbitColor e d
          (execute (ts.flatMap fun t => t.stripWord rows cols (choice t)) a) =
        eval id (ts.map fun t => colorOption t (choice t e d)) (faceIndex ∘ orbitColor e d a) := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, execute_append,
        ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)), hstage t (hsub t List.mem_cons_self),
        List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq]
  exact hg schedule.stages (fun _ ht => ht) q

theorem eval_flatMap_congr {T M G : Type*} [Monoid G] (act : M → G) (ts : List T)
    (words other : T → List M) (h : ∀ t ∈ ts, eval act (words t) = eval act (other t)) :
    eval act (ts.flatMap words) = eval act (ts.flatMap other) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons, eval_append]
    rw [h t List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

/-- Over the complete strip, every sticker at two non-row reference depths is fixed. -/
theorem runStrip_fixes_no_rows {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hd : d ∉ rows) (he : e ∉ rows)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (s : Sticker 2) :
    eval permutation (schedule.runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hi := instantiateDepth_injective hd0 he0 hne
  rw [← mapSticker_projectWord f hf0 hi]
  have h := eval_flatMap_congr (projectTurn f) schedule.stages
    (fun t => t.stripWord rows cols (choice t)) (fun t => cols.map t.columnAt)
    (fun t ht => project_strip_no_rows_of_idle hd0 he0 hne rows cols hr hc hr0 hd he t
      (schedule.idle t ht) (choice t))
  unfold runStrip
  rw [h, mapSticker_projectWord f hf0 hi, schedule.cancelOver _ cols hc]
  rfl

/-- With neither reference depth in the strip's columns, the strip fixes its stickers. -/
theorem runStrip_fixes_no_columns {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (rows cols : List (Fin (m + 1))) (hc : cols.Nodup) (hc0 : 0 ∉ cols)
    (hd : d ∉ cols) (he : e ∉ cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (s : Sticker 2) :
    eval permutation (schedule.runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hi := instantiateDepth_injective hd0 he0 hne
  rw [← mapSticker_projectWord f hf0 hi]
  have h := eval_flatMap_congr (projectTurn f) schedule.stages
    (fun t => t.stripWord rows cols (choice t)) (fun _ => [])
    (fun t _ => project_strip_no_columns rows cols hc hc0 hd he t (choice t))
  unfold runStrip
  rw [h]
  have hnil (ts : List OneTurnStage) : (ts.flatMap fun _ => ([] : List (Move m))) = [] := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simpa only [List.flatMap_cons, List.nil_append] using ih
  rw [hnil, eval_nil]
  rfl

private theorem outside_iff (s : Sticker 2) :
    OneTurnStage.inSelectedOrbit s = false ↔ ∀ i : Fin 24, s ≠ speffz 2 1 i := by
  constructor
  · intro h i he
    have ht : OneTurnStage.inSelectedOrbit s = true :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr (congrArg Subtype.val he)⟩
    rw [h] at ht
    cases ht
  · intro h
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ht
    exact h i (Subtype.ext (beq_iff_eq.mp hi))

private theorem outside_after_turn (s : Sticker 2) (hs : OneTurnStage.inSelectedOrbit s = false)
    (t : Move 2) : OneTurnStage.inSelectedOrbit (permutation t s) = false := by
  rw [outside_iff] at hs ⊢
  intro i he
  obtain ⟨j, hj⟩ := move_preserves_orbit 2 1 (inverse t) i
  rw [inverse_perm] at hj
  exact hs j (by rw [← hj, ← he]; exact (permutation t).symm_apply_apply s |>.symm)

/-- In a strip with one row depth and one column depth present, all reference
stickers outside the targeted chirality are restored by the complete schedule. -/
theorem runStrip_fixes_outside {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (s : Sticker 2) (hs : OneTurnStage.inSelectedOrbit s = false) :
    eval permutation (schedule.runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hne : d ≠ e := fun h => hdis hd (h ▸ he : d ∈ cols)
  have hd0 : d ≠ 0 := fun h => hr0 (h ▸ hd)
  have he0 : e ≠ 0 := fun h => hc0 (h ▸ he)
  have hi := instantiateDepth_injective hd0 he0 hne
  have h (ts : List OneTurnStage) (hsub : ∀ t ∈ ts, t ∈ schedule.stages)
      (u : Sticker 2) (hu : OneTurnStage.inSelectedOrbit u = false) :
      eval (projectTurn f) (ts.flatMap fun t => t.stripWord rows cols (choice t)) u =
        eval permutation (ts.map OneTurnStage.column) u := by
    induction ts generalizing u with
    | nil => rfl
    | cons t ts ih =>
      have ht := hsub t List.mem_cons_self
      rw [List.flatMap_cons, List.map_cons, eval_append, eval_cons, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, project_strip_active_checked rows cols hr hc hr0 hc0 hdis hd he t
          (schedule.checked t ht) (schedule.idle t ht).2,
        t.outside_action _ (schedule.outside t ht _) _ hu]
      exact ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) _ (outside_after_turn _ hu _)
  rw [← mapSticker_projectWord f hf0 hi, runStrip, h schedule.stages (fun _ ht => ht) s hs,
    schedule.cancelReference]
  rfl

open Finset

theorem disjoint_depths {m : ℕ} (S C : Finset (Fin m)) (h : Disjoint S C) :
    List.Disjoint (depthList S) (depthList C) := by
  intro d hd hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  exact Finset.disjoint_left.mp h (by simpa using hi) ((mem_depthList _ i).mp hc)

theorem runStrip_cell {m : ℕ} (S C : Finset (Fin m)) (hdisjoint : Disjoint S C)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (q : State m) (i j : Fin m) (hne : i ≠ j) :
    let grid := centerGrid m faceIndex
    let out := grid.cell (execute (schedule.runStrip (depthList S) (depthList C) choice) q) j i
    let input := grid.cell q j i
    out = if i ∈ S ∧ j ∈ C then
      input.map (fun q => eval id (schedule.stages.map fun t => colorOption t (choice t j.succ i.succ)) q)
      else input := by
  dsimp only
  let rows := depthList S
  let cols := depthList C
  have hr := depthList_nodup S
  have hc := depthList_nodup C
  have hr0 := depthList_nonzero S
  have hc0 := depthList_nonzero C
  have hdis := disjoint_depths S C hdisjoint
  have hin (p : Fin m) : p.succ ∈ rows ↔ p ∈ S := mem_depthList _ _
  have hout (p : Fin m) : p.succ ∈ cols ↔ p ∈ C := mem_depthList _ _
  have hij : i.succ ≠ j.succ := fun h => hne (Fin.succ_injective m h)
  by_cases ht : i ∈ S ∧ j ∈ C
  · rw [ite_eq_left ht]
    simp only [centerGrid, Ne.symm hne, ite_false, Option.map_some, Option.some.injEq]
    exact schedule.runStrip_selected rows cols hr hc hr0 hc0 hdis ((hin i).mpr ht.1) ((hout j).mpr ht.2)
      choice q
  · rw [ite_eq_right ht]
    simp only [centerGrid, Ne.symm hne, ite_false, Option.some.injEq]
    funext k
    apply congrArg faceIndex
    apply execute_of_fixed
    by_cases hrow : i ∉ S ∧ j ∉ S
    · simpa only [mapSpeffz] using schedule.runStrip_fixes_no_rows
        (Fin.succ_ne_zero j) (Fin.succ_ne_zero i) (Ne.symm hij) rows cols hr hc hr0
        (fun h => hrow.2 ((hin j).mp h)) (fun h => hrow.1 ((hin i).mp h)) choice (speffz 1 2 k)
    by_cases hcol : i ∉ C ∧ j ∉ C
    · simpa only [mapSpeffz] using schedule.runStrip_fixes_no_columns
        (Fin.succ_ne_zero j) (Fin.succ_ne_zero i) (Ne.symm hij) rows cols hc hc0
        (fun h => hcol.2 ((hout j).mp h)) (fun h => hcol.1 ((hout i).mp h)) choice (speffz 1 2 k)
    have hreverse : j ∈ S ∧ i ∈ C := by
      have hd := Finset.disjoint_left.mp hdisjoint
      by_cases hi : i ∈ S
      · exact (hcol ⟨fun hc => hd hi hc, fun hj => ht ⟨hi, hj⟩⟩).elim
      · have hj : j ∈ S := by by_contra hn; exact hrow ⟨hi, hn⟩
        exact ⟨hj, by by_contra hn; exact hcol ⟨hn, fun hc => hd hj hc⟩⟩
    have hwrong : OneTurnStage.inSelectedOrbit (speffz (m := 2) 1 2 k) = false := by
      rw [outside_iff]
      intro u he
      exact (by decide : (1 : Fin 3) ≠ 2) (speffz_eq_parameters he).1
    simpa only [mapSpeffz] using schedule.runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis
      ((hin j).mpr hreverse.1) ((hout i).mpr hreverse.2) choice (speffz 1 2 k) hwrong
private theorem map_liftOne {m : ℕ} (f : Fin 3 → Fin (m + 1)) (h0 : f 0 = 0)
    (d : Fin 3) (s : Sticker 1) :
    mapSticker f h0 (liftOne d s) = liftOne (f d) s := by
  have hf : f ∘ untagDepth d = untagDepth (f d) := by
    funext k
    fin_cases k
    · exact h0
    · rfl
  apply Subtype.ext
  change mapSlot (f ∘ untagDepth d) s.val = mapSlot (untagDepth (f d)) s.val
  rw [hf]

private theorem liftOne_outside (d : Fin 3) (s : Sticker 1) :
    OneTurnStage.inSelectedOrbit (liftOne d s) = false := by
  rw [outside_iff]
  intro k he
  have h : OneDepth d (speffz 2 1 k) := he ▸ liftOne_depths d s
  have h₁ : ∃ a : Axis, (coordinate a (speffz (m := 2) 2 1 k).val.1).1 = 1 := by
    fin_cases k <;> first | exact ⟨.x, rfl⟩ | exact ⟨.y, rfl⟩ | exact ⟨.z, rfl⟩
  have h₂ : ∃ a : Axis, (coordinate a (speffz (m := 2) 2 1 k).val.1).1 = 2 := by
    fin_cases k <;> first | exact ⟨.x, rfl⟩ | exact ⟨.y, rfl⟩ | exact ⟨.z, rfl⟩
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hda := h a
  have hdb := h b
  rw [ha] at hda
  rw [hb] at hdb
  exact (by decide : (1 : Fin 3) ≠ 2)
    ((hda.resolve_left (by decide)).trans (hdb.resolve_left (by decide)).symm)

theorem runStrip_fixes_liftOne {m : ℕ} (S C : Finset (Fin m))
    (hdisjoint : Disjoint S C) (i j : Fin m)
    (hij : i ≠ j) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (s : Sticker 1) :
    eval permutation (schedule.runStrip (depthList S) (depthList C) choice) (liftOne i.succ s) =
      liftOne i.succ s := by
  let rows := depthList S
  let cols := depthList C
  have hr := depthList_nodup S
  have hc := depthList_nodup C
  have hr0 := depthList_nonzero S
  have hc0 := depthList_nonzero C
  have hdis := disjoint_depths S C hdisjoint
  have hin (p : Fin m) : p.succ ∈ rows ↔ p ∈ S := mem_depthList _ _
  have hout (p : Fin m) : p.succ ∈ cols ↔ p ∈ C := mem_depthList _ _
  have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
  have hrow : mapSticker (instantiateDepth i.succ j.succ) rfl (liftOne 1 s) = liftOne i.succ s :=
    map_liftOne _ rfl 1 s
  have hcol : mapSticker (instantiateDepth j.succ i.succ) rfl (liftOne 2 s) = liftOne i.succ s :=
    map_liftOne _ rfl 2 s
  by_cases hrow' : i ∉ S ∧ j ∉ S
  · have h := schedule.runStrip_fixes_no_rows (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hne rows cols
      hr hc hr0 (fun h => hrow'.1 ((hin i).mp h)) (fun h => hrow'.2 ((hin j).mp h))
      choice (liftOne 1 s)
    simpa only [hrow] using h
  by_cases hcol' : i ∉ C ∧ j ∉ C
  · have h := schedule.runStrip_fixes_no_columns (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hne rows cols
      hc hc0 (fun h => hcol'.1 ((hout i).mp h)) (fun h => hcol'.2 ((hout j).mp h))
      choice (liftOne 1 s)
    simpa only [hrow] using h
  have hcase : (i ∈ S ∧ j ∈ C) ∨ (j ∈ S ∧ i ∈ C) := by
    have hd := Finset.disjoint_left.mp hdisjoint
    by_cases hi : i ∈ S
    · exact .inl ⟨hi, by by_contra hn; exact hcol' ⟨fun hc => hd hi hc, hn⟩⟩
    · have hj : j ∈ S := by by_contra hn; exact hrow' ⟨hi, hn⟩
      exact .inr ⟨hj, by by_contra hn; exact hcol' ⟨hn, fun hc => hd hj hc⟩⟩
  rcases hcase with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · have h := schedule.runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis ((hin i).mpr hi) ((hout j).mpr hj)
      choice (liftOne 1 s) (liftOne_outside 1 s)
    simpa only [hrow] using h
  · have h := schedule.runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis ((hin j).mpr hj) ((hout i).mpr hi)
      choice (liftOne 2 s) (liftOne_outside 2 s)
    simpa only [hcol] using h


end OneTurnSchedule

end Rubik.Cube
