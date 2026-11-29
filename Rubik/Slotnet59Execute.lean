module

public import Rubik.Slotnet59Routing
public import Rubik.Slotnet59StripEffect
public import Rubik.Slotnet59ColumnCancel
public import Rubik.CenterQuadratic
import Mathlib.Tactic

/-! Execute the complete strip program on a center orbit. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network TwoOptionNetwork

set_option maxRecDepth 8192 in
private theorem stages_nodup : stages.Nodup := by
  apply List.Nodup.of_map (f := fun t : OneTurnStage => (t.cyclesOff, t.cyclesOn, t.baseline.length, t.switch.length))
  decide +kernel

private theorem choices_of_routes {T S : Type*} [DecidableEq T]
    (option : T → Bool → Equiv.Perm S) (ts : List T) {input output : S}
    (hn : ts.Nodup) (h : Routes (ts.map option) input output) :
    ∃ choice : T → Bool, eval id (ts.map fun t => option t (choice t)) input = output := by
  induction ts generalizing input with
  | nil => exact ⟨fun _ => false, h⟩
  | cons t ts ih =>
    obtain ⟨b, hb⟩ := h
    obtain ⟨choice, hc⟩ := ih (List.nodup_cons.mp hn).2 hb
    refine ⟨fun u => if u = t then b else choice u, ?_⟩
    simp only [List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq, ite_true]
    have he : ts.map (fun u => option u (if u = t then b else choice u)) =
        ts.map (fun u => option u (choice u)) := by
      apply List.map_congr_left
      intro u hu
      have hut : u ≠ t := fun h => (List.nodup_cons.mp hn).1 (h ▸ hu)
      rw [ite_eq_right hut]
    rw [he]
    exact hc

theorem sorts_with_choices (cover : FirstCover) (q : Fin 24 → Color)
    (hq : Reorders orbitTarget q) :
    ∃ choice : OneTurnStage → Bool,
      eval id (stages.map fun t => colorOption t (choice t)) q = orbitTarget := by
  classical
  exact choices_of_routes colorOption stages stages_nodup (sorts cover q hq)

/-- The physical words of all 59 stages for a single strip. -/
def runStrip {m : ℕ} (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  stages.flatMap fun t => t.stripWord rows cols (choice t)

private theorem execute_append {m : ℕ} (u v : List (Move m)) (q : State m) :
    execute (u ++ v) q = execute v (execute u q) :=
  (centerGrid m faceIndex).execute_append u v q

theorem runStrip_selected {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (q : State m) :
    faceIndex ∘ orbitColor e d (execute (runStrip rows cols choice) q) =
      eval id (stages.map fun t => colorOption t (choice t e d)) (faceIndex ∘ orbitColor e d q) := by
  have hstage (t : OneTurnStage) (ht : t ∈ stages) (a : State m) :
      faceIndex ∘ orbitColor e d (execute (t.stripWord rows cols (choice t)) a) =
        colorOption t (choice t e d) (faceIndex ∘ orbitColor e d a) := by
    rw [colorOption_action]
    funext i
    have happ := strip_selected rows cols hr hc hr0 hc0 hdis hd he t ht (choice t)
      ((t.wirePerm (choice t e d)).symm i)
    rw [Equiv.apply_symm_apply] at happ
    have hb := (Equiv.symm_apply_eq _).mpr happ.symm
    change faceIndex (a ((eval permutation (t.stripWord rows cols (choice t))).symm
        (speffz e d i))) =
      faceIndex (a (speffz e d ((t.wirePerm (choice t e d)).symm i)))
    rw [hb]
  have hg (ts : List OneTurnStage) (hsub : ∀ t ∈ ts, t ∈ stages) (a : State m) :
      faceIndex ∘ orbitColor e d
          (execute (ts.flatMap fun t => t.stripWord rows cols (choice t)) a) =
        eval id (ts.map fun t => colorOption t (choice t e d)) (faceIndex ∘ orbitColor e d a) := by
    induction ts generalizing a with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, execute_append,
        ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)), hstage t (hsub t List.mem_cons_self),
        List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq]
  exact hg stages (fun _ ht => ht) q

private theorem eval_flatMap_congr {T M G : Type*} [Monoid G] (act : M → G) (ts : List T)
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
    eval permutation (runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hi := instantiateDepth_injective hd0 he0 hne
  rw [← mapSticker_projectWord f hf0 hi]
  have h := eval_flatMap_congr (projectTurn f) stages
    (fun t => t.stripWord rows cols (choice t)) (fun t => cols.map t.columnAt)
    (fun t ht => project_strip_no_rows hd0 he0 hne rows cols hr hc hr0 hd he t ht (choice t))
  unfold runStrip
  rw [h, mapSticker_projectWord f hf0 hi, columns_cancel_over cols hc]
  rfl

/-- With neither reference depth in the strip's columns, the strip fixes its stickers. -/
theorem runStrip_fixes_no_columns {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (rows cols : List (Fin (m + 1))) (hc : cols.Nodup) (hc0 : 0 ∉ cols)
    (hd : d ∉ cols) (he : e ∉ cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (s : Sticker 2) :
    eval permutation (runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hi := instantiateDepth_injective hd0 he0 hne
  rw [← mapSticker_projectWord f hf0 hi]
  have h := eval_flatMap_congr (projectTurn f) stages
    (fun t => t.stripWord rows cols (choice t)) (fun _ => [])
    (fun t _ => project_strip_no_columns rows cols hc hc0 hd he t (choice t))
  unfold runStrip
  rw [h]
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
    eval permutation (runStrip rows cols choice) (mapSticker (instantiateDepth d e) rfl s) =
      mapSticker (instantiateDepth d e) rfl s := by
  let f := instantiateDepth d e
  have hf0 : f 0 = 0 := rfl
  have hne : d ≠ e := fun h => hdis hd (h ▸ he : d ∈ cols)
  have hd0 : d ≠ 0 := fun h => hr0 (h ▸ hd)
  have he0 : e ≠ 0 := fun h => hc0 (h ▸ he)
  have hi := instantiateDepth_injective hd0 he0 hne
  have h (ts : List OneTurnStage) (hsub : ∀ t ∈ ts, t ∈ stages)
      (u : Sticker 2) (hu : OneTurnStage.inSelectedOrbit u = false) :
      eval (projectTurn f) (ts.flatMap fun t => t.stripWord rows cols (choice t)) u =
        eval permutation (ts.map OneTurnStage.column) u := by
    induction ts generalizing u with
    | nil => rfl
    | cons t ts ih =>
      have ht := hsub t List.mem_cons_self
      rw [List.flatMap_cons, List.map_cons, eval_append, eval_cons, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, project_strip_active rows cols hr hc hr0 hc0 hdis hd he t ht,
        t.outside_action _ (reference_outside t ht _) _ hu]
      exact ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) _ (outside_after_turn _ hu _)
  rw [← mapSticker_projectWord f hf0 hi, runStrip, h stages (fun _ ht => ht) s hs,
    columns_cancel]
  rfl

open Finset

private theorem disjoint_depths {m : ℕ} (S C : Finset (Fin m)) (h : Disjoint S C) :
    List.Disjoint (depthList S) (depthList C) := by
  intro d hd hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  exact Finset.disjoint_left.mp h (by simpa using hi) ((mem_depthList _ i).mp hc)

private theorem runStrip_cell {m : ℕ} (S C : Finset (Fin m)) (hdisjoint : Disjoint S C)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (q : State m) (i j : Fin m) (hne : i ≠ j) :
    let grid := centerGrid m faceIndex
    let out := grid.cell (execute (runStrip (depthList S) (depthList C) choice) q) j i
    let input := grid.cell q j i
    out = if i ∈ S ∧ j ∈ C then
      input.map (fun q => eval id (stages.map fun t => colorOption t (choice t j.succ i.succ)) q)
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
    exact runStrip_selected rows cols hr hc hr0 hc0 hdis ((hin i).mpr ht.1) ((hout j).mpr ht.2)
      choice q
  · rw [ite_eq_right ht]
    simp only [centerGrid, Ne.symm hne, ite_false, Option.some.injEq]
    funext k
    apply congrArg faceIndex
    apply execute_of_fixed
    by_cases hrow : i ∉ S ∧ j ∉ S
    · simpa only [mapSpeffz] using runStrip_fixes_no_rows
        (Fin.succ_ne_zero j) (Fin.succ_ne_zero i) (Ne.symm hij) rows cols hr hc hr0
        (fun h => hrow.2 ((hin j).mp h)) (fun h => hrow.1 ((hin i).mp h)) choice (speffz 1 2 k)
    by_cases hcol : i ∉ C ∧ j ∉ C
    · simpa only [mapSpeffz] using runStrip_fixes_no_columns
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
    simpa only [mapSpeffz] using runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis
      ((hin j).mpr hreverse.1) ((hout i).mpr hreverse.2) choice (speffz 1 2 k) hwrong

def stripRowsWithin {m : ℕ} (D : Finset (Fin m)) (w k : ℕ) :=
  RectangleStage.stripRows m w k ∩ D

/-- Run a strip against the column depths outside that strip. -/
def partitionStrips {m : ℕ} (D : Finset (Fin m)) (w : ℕ) : List (List (Fin (m + 1)) × List (Fin (m + 1))) :=
  (List.range (m / w + 1)).map fun k =>
    let S := stripRowsWithin D w k
    (depthList S, depthList (D \ S))

theorem partitionStrips_count {m : ℕ} (D : Finset (Fin m)) (w : ℕ) :
    (partitionStrips D w).length ≤ (m + 1) / w + 1 := by
  simpa [partitionStrips] using Nat.div_le_div_right (Nat.le_succ m) (c := w)

theorem partitionStrips_size {m : ℕ} (D : Finset (Fin m)) (w : ℕ) (hw : 0 < w) {strip}
    (hs : strip ∈ partitionStrips D w) : strip.1.length ≤ w ∧ strip.2.length ≤ m + 1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
  simp only [depthList, List.length_map, length_sort]
  exact ⟨(card_le_card inter_subset_left).trans (RectangleStage.stripRows_card_le m w k hw),
    (Finset.card_le_univ _).trans (by simp)⟩

theorem execute_partitionStrips {m w : ℕ} (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (q : State m)
    (i j : Fin m) (hne : i ≠ j) :
    let word := plan (partitionStrips D w) (fun _ => choice)
    faceIndex ∘ orbitColor j.succ i.succ (execute word q) =
      if i ∈ D ∧ j ∈ D ∧ i.val / w ≠ j.val / w then
        eval id (stages.map fun t => colorOption t (choice t j.succ i.succ))
          (faceIndex ∘ orbitColor j.succ i.succ q)
      else faceIndex ∘ orbitColor j.succ i.succ q := by
  let grid := centerGrid m faceIndex
  let hit (k : ℕ) := decide (i ∈ D ∧ j ∈ D ∧ i.val / w = k ∧ j.val / w ≠ k)
  let action : Option (Fin 24 → Color) → Option (Fin 24 → Color) := Option.map (fun q =>
    eval id (stages.map fun t => colorOption t (choice t j.succ i.succ)) q)
  let words (k : ℕ) := runStrip (depthList (stripRowsWithin D w k))
    (depthList (D \ stripRowsWithin D w k)) choice
  have hexec (k : ℕ) (_ : k ∈ List.range (m / w + 1)) (r : State m) :
      grid.cell (grid.execute (words k) r) j i =
        if hit k then action (grid.cell r j i) else grid.cell r j i := by
    change grid.cell (execute (words k) r) j i = _
    have H := runStrip_cell (stripRowsWithin D w k) (D \ stripRowsWithin D w k)
      disjoint_sdiff choice r i j hne
    dsimp only at H
    have he : (i ∈ stripRowsWithin D w k ∧ j ∈ D \ stripRowsWithin D w k) ↔
        i ∈ D ∧ j ∈ D ∧ i.val / w = k ∧ j.val / w ≠ k := by
      simp only [stripRowsWithin, RectangleStage.stripRows, mem_inter, mem_sdiff,
        mem_filter, mem_univ, true_and]
      tauto
    by_cases hh : i ∈ stripRowsWithin D w k ∧ j ∈ D \ stripRowsWithin D w k
    · rw [ite_eq_left hh] at H
      simpa only [grid, words, hit, action, decide_eq_true_eq, ite_eq_left (he.mp hh)] using H
    · rw [ite_eq_right hh] at H
      simpa only [grid, words, hit, action, decide_eq_true_eq, ite_eq_right (mt he.mpr hh)] using H
  have huniq (k : ℕ) (_ : k ∈ List.range (m / w + 1)) (l : ℕ) (_ : l ∈ List.range (m / w + 1))
      (hk : hit k = true) (hl : hit l = true) : k = l :=
    (of_decide_eq_true hk).2.2.1.symm.trans (of_decide_eq_true hl).2.2.1
  have hany : (List.range (m / w + 1)).any hit = true ↔ i ∈ D ∧ j ∈ D ∧ i.val / w ≠ j.val / w := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, _, hk⟩
      obtain ⟨hi, hj, he, hn⟩ := of_decide_eq_true hk
      exact ⟨hi, hj, fun h => hn (h.symm.trans he)⟩
    · rintro ⟨hi, hj, h⟩
      exact ⟨i.val / w,
        List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)),
        decide_eq_true ⟨hi, hj, rfl, Ne.symm h⟩⟩
  have h := RectangleStage.execute_unique (grid := grid) _ words hit action j i hexec
    List.nodup_range huniq q
  have hword : (List.range (m / w + 1)).flatMap words =
      plan (partitionStrips D w) (fun _ => choice) := by
    simp only [plan, partitionStrips, List.flatMap_map, words, runStrip]
  rw [hword] at h
  simp only [grid, centerGrid, Ne.symm hne, ite_false, action, Option.map_some, hany] at h
  dsimp only
  split
  · rename_i hs
    rw [ite_eq_left hs] at h
    exact Option.some.inj h
  · rename_i hs
    rw [ite_eq_right hs] at h
    exact Option.some.inj h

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

private theorem runStrip_fixes_liftOne {m : ℕ} (S C : Finset (Fin m))
    (hdisjoint : Disjoint S C) (i j : Fin m)
    (hij : i ≠ j) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) (s : Sticker 1) :
    eval permutation (runStrip (depthList S) (depthList C) choice) (liftOne i.succ s) =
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
  · have h := runStrip_fixes_no_rows (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hne rows cols
      hr hc hr0 (fun h => hrow'.1 ((hin i).mp h)) (fun h => hrow'.2 ((hin j).mp h))
      choice (liftOne 1 s)
    simpa only [hrow] using h
  by_cases hcol' : i ∉ C ∧ j ∉ C
  · have h := runStrip_fixes_no_columns (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hne rows cols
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
  · have h := runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis ((hin i).mpr hi) ((hout j).mpr hj)
      choice (liftOne 1 s) (liftOne_outside 1 s)
    simpa only [hrow] using h
  · have h := runStrip_fixes_outside rows cols hr hc hr0 hc0 hdis ((hin j).mpr hj) ((hout i).mpr hi)
      choice (liftOne 2 s) (liftOne_outside 2 s)
    simpa only [hcol] using h

set_option maxHeartbeats 1000000 in
/-- Every complete strip restores the stickers of every single-depth projection. -/
theorem partitionStrips_fixes_oneDepth {m w : ℕ} (D : Finset (Fin m)) (hm : 1 < m)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
    eval permutation (plan (partitionStrips D w) (fun _ => choice)) s = s := by
  obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hs
  obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j := by
    let a : Fin m := ⟨0, by omega⟩
    by_cases hi : i = a
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hi]
      exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
    · exact ⟨a, hi⟩
  let words (k : ℕ) := runStrip (depthList (stripRowsWithin D w k))
    (depthList (D \ stripRowsWithin D w k)) choice
  have h (ts : List ℕ) : eval permutation (ts.flatMap words) (liftOne i.succ ref) =
      liftOne i.succ ref := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
      have hf := runStrip_fixes_liftOne (stripRowsWithin D w t) (D \ stripRowsWithin D w t)
        disjoint_sdiff i j hij choice ref
      change eval permutation (words t) (liftOne i.succ ref) = _ at hf
      rw [hf, ih]
  simpa only [plan, partitionStrips, runStrip, List.flatMap_map, words] using h _

private theorem word_avoids_depth {m : ℕ} (d : Fin (m + 1)) (hd : d ≠ 0)
    (rows cols : List (Fin (m + 1))) (hr : d ∉ rows) (hc : d ∉ cols)
    (t : OneTurnStage) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    ∀ u ∈ t.stripWord rows cols choice, u.2.1.1 ≠ d := by
  have hbatch (rs : List (Fin (m + 1))) (hs : d ∉ rs) (word : List (Move 2)) :
      ∀ u ∈ batchWord rs [] word, u.2.1.1 ≠ d := by
    intro u hu
    obtain ⟨⟨a, ⟨i, b⟩, q⟩, _, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    change j ∈ depthsFor rs [] i at hj
    change j ≠ d
    fin_cases i
    · simp [depthsFor] at hj
      simp [hj, hd.symm]
    · exact fun h => hs (h ▸ hj)
    · simp [depthsFor] at hj
  let P (w : List (Move m)) := ∀ u ∈ w, u.2.1.1 ≠ d
  have happ {w v : List (Move m)} (hw : P w) (hv : P v) : P (w ++ v) :=
    fun u hu => (List.mem_append.mp hu).elim (hw u) (hv u)
  have hund {w : List (Move m)} (hw : P w) : P (undo inverse w) := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    have h := hw a (List.mem_reverse.mp ha)
    rcases a with ⟨axis, coord, angle⟩
    cases angle <;> exact h
  let sw (r : Fin (m + 1)) : List (Move m) := batchWord [r] [] t.switch
  have hcolumn (rs cs : List (Fin (m + 1))) (hr : d ∉ rs) (hc : d ∉ cs) :
      P (OneTurnStrip.columnWord inverse sw t.columnAt choice rs cs) := by
    induction rs generalizing cs with
    | nil =>
      intro u hu
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hu
      exact fun he => hc (he ▸ h)
    | cons r rs ih =>
      have hs : P (sw r) := hbatch [r] (fun h => hr (List.mem_cons.mpr
        (.inl (List.mem_singleton.mp h)))) _
      have hr' : d ∉ rs := fun h => hr (List.mem_cons_of_mem _ h)
      change P (_ ++ _ ++ _ ++ _)
      exact happ (happ (happ (ih _ hr' (fun h => hc (List.mem_of_mem_filter h))) hs)
        (ih _ hr' (fun h => hc (List.mem_of_mem_filter h)))) (hund hs)
  exact happ (happ (hbatch rows hr _) (hcolumn rows cols hr hc)) (hund (hbatch rows hr _))

/-- The strip program never turns a depth omitted from its set of rows and columns. -/
theorem partitionStrips_avoids {m w : ℕ} (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (hi : i ∉ D) :
    ∀ u ∈ plan (partitionStrips D w) (fun _ => choice), u.2.1.1 ≠ i.succ := by
  intro u hu
  obtain ⟨pair, hp, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨t, _, hu⟩ := List.mem_flatMap.mp hu
  exact word_avoids_depth i.succ (Fin.succ_ne_zero i) _ _
    (fun h => hi (mem_inter.mp ((mem_depthList _ i).mp h)).2)
    (fun h => hi (mem_sdiff.mp ((mem_depthList _ i).mp h)).1) t _ u hu

open Filter

/-- Given coverage of the first phase, slotnet59 solves every orbit whose
two depths lie in different strips, within the 59/4 leading budget.
The word also preserves every single-depth projection. -/
theorem cross_strip_upper (cover : FirstCover) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let w := stripWidth ((m + 1 : ℕ) : ℝ)
      ∀ scramble : List (Move m),
        ∃ word : List (Move m),
          (∀ i j : Fin m, i.val / w ≠ j.val / w →
            orbitColor j.succ i.succ (execute word (execute scramble solved)) =
              orbitColor j.succ i.succ solved) ∧
          (∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s → eval permutation word s = s) ∧
          (word.length : ℝ) ≤ (59 / 4 + ε) *
            (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have hw := tendsto_natCast_atTop_atTop.eventually stripWidth_eventually_pos
  filter_upwards [plan_budget_eventually ε hε, eventually_atTop.mpr
      (by obtain ⟨N, hN⟩ := eventually_atTop.mp hw
          exact ⟨N, fun m hm => hN (m + 1) (Nat.le_trans hm (Nat.le_succ _))⟩),
      eventually_ge_atTop (2 : ℕ)] with m hbudget hw hm
  dsimp only
  intro scramble
  let w := stripWidth ((m + 1 : ℕ) : ℝ)
  let q := execute scramble solved
  have hroute (e d : Fin (m + 1)) : ∃ choice : OneTurnStage → Bool,
      eval id (stages.map fun t => colorOption t (choice t)) (faceIndex ∘ orbitColor e d q) =
        orbitTarget := by
    apply sorts_with_choices cover
    obtain ⟨p, hp⟩ := orbitColor_reordered e d scramble
    exact ⟨p, by rw [← labeled_solved_orbit e d, hp]; rfl⟩
  choose choice hchoice using hroute
  let bits := fun t e d => choice e d t
  refine ⟨plan (partitionStrips (univ : Finset (Fin m)) w) (fun _ => bits), ?_, ?_, ?_⟩
  · intro i j hdiff
    have hne : i ≠ j := fun h => hdiff (congrArg (fun k : Fin m => k.val / w) h)
    have h := execute_partitionStrips (w := w) univ bits q i j hne
    dsimp only at h
    rw [ite_eq_left ⟨mem_univ _, mem_univ _, hdiff⟩, hchoice j.succ i.succ,
      ← labeled_solved_orbit j.succ i.succ] at h
    funext k
    exact faceIndex_injective (congrFun h k)
  · exact partitionStrips_fixes_oneDepth univ (by omega) bits
  · exact hbudget _ _ (partitionStrips_count univ w) (fun _ hs => partitionStrips_size univ w hw hs)

end Rubik.Cube.Slotnet59
