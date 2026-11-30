module

public import Rubik.OneTurnStageProjection
public import Rubik.Slotnet59Idle
import Mathlib.Tactic

/-! In a strip with disjoint row and column depths, the shared row walk
induces the selected option on each targeted orbit of slotnet59. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open OneTurnStage.Projection

theorem project_strip_active {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (hd : d ∈ rows) (he : e ∈ cols)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) =
      eval permutation (batchWord [1] [2] (t.word (choice e d))) :=
  project_strip_active_checked rows cols hr hc hr0 hc0 hdis hd he t
    (reference_checked t ht) (reference_idle t ht).2 choice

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
    ← project_column hd0 he0 hne t (reference_checked t ht), mapSticker_projectTurn _ rfl hf]

theorem project_strip_no_columns {m : ℕ} {d e : Fin (m + 1)}
    (rows cols : List (Fin (m + 1))) (hc : cols.Nodup) (hc0 : 0 ∉ cols)
    (hd : d ∉ cols) (he : e ∉ cols)
    (t : OneTurnStage) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) = 1 :=
  OneTurnStage.Projection.project_strip_no_columns rows cols hc hc0 hd he t choice

theorem project_strip_no_rows {m : ℕ} {d e : Fin (m + 1)}
    (hd0 : d ≠ 0) (he0 : e ≠ 0) (hne : d ≠ e)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hd : d ∉ rows) (he : e ∉ rows)
    (t : OneTurnStage) (ht : t ∈ stages) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval (projectTurn (instantiateDepth d e)) (t.stripWord rows cols choice) =
      eval (projectTurn (instantiateDepth d e)) (cols.map t.columnAt) :=
  project_strip_no_rows_of_idle hd0 he0 hne rows cols hr hc hr0 hd he t (reference_idle t ht) choice

end Rubik.Cube.Slotnet59
