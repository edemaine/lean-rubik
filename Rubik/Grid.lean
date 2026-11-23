module

public import Rubik.Rectangles
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Batching any rectangle stage into strips, with its finite move bound. -/

@[expose] public section

namespace Rubik

open Finset
open scoped BigOperators

/-- The cell projection of a puzzle and its move-word action. -/
structure Grid (M Q C I J : Type*) where
  execute : List M → Q → Q
  execute_nil : ∀ q, execute [] q = q
  execute_append : ∀ u v q, execute (u ++ v) q = execute v (execute u q)
  cell : Q → I → J → C

/-- An operation which is simultaneously realizable on any combinatorial rectangle. -/
structure RectangleStage {M Q C I J : Type*} [DecidableEq I] [DecidableEq J]
    (grid : Grid M Q C I J) where
  action : C → C
  word : Finset I → Finset J → List M
  fixed : ℕ
  rowCost : ℕ
  columnCost : ℕ
  effect : ∀ rows cols q i j, grid.cell (grid.execute (word rows cols) q) i j =
    if i ∈ rows ∧ j ∈ cols then action (grid.cell q i j) else grid.cell q i j
  length_le : ∀ rows cols, (word rows cols).length ≤
    fixed + rowCost * rows.card + columnCost * cols.card

namespace RectangleStage

variable {M Q C I J : Type*} [DecidableEq I] [DecidableEq J]
variable {grid : Grid M Q C I J}

omit [DecidableEq I] [DecidableEq J] in
private theorem execute_unique {K : Type*} (indices : List K)
    (words : K → List M) (hit : K → Bool) (action : C → C)
    (i : I) (j : J) (hword : ∀ k ∈ indices, ∀ q : Q,
      grid.cell (grid.execute (words k) q) i j = if hit k then action (grid.cell q i j) else grid.cell q i j)
    (hnodup : indices.Nodup)
    (hunique : ∀ k ∈ indices, ∀ l ∈ indices, hit k = true → hit l = true → k = l)
    (q : Q) :
    grid.cell (grid.execute (indices.flatMap words) q) i j =
      if indices.any hit then action (grid.cell q i j) else grid.cell q i j := by
  induction indices generalizing q with
  | nil => simp [grid.execute_nil]
  | cons k indices ih =>
    have hmem : ∀ l ∈ indices, l ∈ k :: indices := fun l hl => List.mem_cons_of_mem _ hl
    have hk : k ∈ k :: indices := by simp
    rw [List.flatMap_cons, grid.execute_append,
      ih (fun l hl => hword l (hmem l hl)) (List.nodup_cons.mp hnodup).2
        (fun l hl v hv => hunique l (hmem l hl) v (hmem v hv)),
      hword k hk]
    cases h : hit k with
    | false => simp [h]
    | true =>
      have hnone : indices.any hit = false := by
        apply Bool.eq_false_iff.mpr
        intro hy
        obtain ⟨l, hl, hyes⟩ := List.any_eq_true.mp hy
        have heq := hunique k hk l (hmem l hl) h hyes
        exact (List.nodup_cons.mp hnodup).1 (heq ▸ hl)
      simp [h, hnone]

/-- Execute one stage on a strip using the supplied enumeration of row patterns. -/
def stripWordUsing (stage : RectangleStage grid) (hit : I → J → Bool)
    (strip : Finset I) (allColumns : Finset J) (patterns : List (Finset I)) : List M :=
  patterns.flatMap fun rows => stage.word rows (columns hit strip allColumns rows)

noncomputable def stripWord (stage : RectangleStage grid) (hit : I → J → Bool)
    (strip : Finset I) (allColumns : Finset J) : List M :=
  stripWordUsing stage hit strip allColumns strip.powerset.toList

theorem execute_stripWordUsing (stage : RectangleStage grid) (hit : I → J → Bool) (strip : Finset I)
    (allColumns : Finset J) (q : Q) (i : I) (j : J) (patterns : List (Finset I))
    (hpatterns : patterns.Perm strip.powerset.toList) :
    grid.cell (grid.execute (stripWordUsing stage hit strip allColumns patterns) q) i j =
      if i ∈ strip ∧ j ∈ allColumns ∧ hit i j = true
      then stage.action (grid.cell q i j) else grid.cell q i j := by
  let active := fun rows : Finset I => decide (i ∈ rows ∧ j ∈ columns hit strip allColumns rows)
  have ha : patterns.any active = true ↔
      i ∈ strip ∧ j ∈ allColumns ∧ hit i j = true := by
    rw [List.any_eq_true]
    simp only [active, hpatterns.mem_iff, mem_toList, decide_eq_true_eq]
    constructor
    · rintro ⟨rows, _, hir, hjr⟩
      obtain ⟨hj, heq⟩ := mem_filter.mp hjr
      subst rows
      exact ⟨(mem_filter.mp hir).1, hj, (mem_filter.mp hir).2⟩
    · rintro ⟨hi, hj, hb⟩
      exact ⟨pattern hit strip j, pattern_mem_powerset _ _ _, mem_filter.mpr ⟨hi, hb⟩,
        mem_filter.mpr ⟨hj, rfl⟩⟩
  have hword (rows : Finset I) (_ : rows ∈ patterns) (q' : Q) :
      grid.cell (grid.execute (stage.word rows (columns hit strip allColumns rows)) q') i j =
        if active rows then stage.action (grid.cell q' i j) else grid.cell q' i j := by
    simpa [active] using stage.effect rows (columns hit strip allColumns rows) q' i j
  have hunique (rows : Finset I) (_ : rows ∈ patterns) (rows' : Finset I)
      (_ : rows' ∈ patterns) (hr : active rows = true) (hr' : active rows' = true) :
      rows = rows' := by
    have h₁ := (mem_filter.mp ((of_decide_eq_true hr).2)).2
    have h₂ := (mem_filter.mp ((of_decide_eq_true hr').2)).2
    exact h₁.symm.trans h₂
  unfold stripWordUsing
  rw [execute_unique _ _ active (stage.action) i j hword
    (hpatterns.symm.nodup strip.powerset.nodup_toList) hunique]
  simp only [ha]

theorem execute_stripWord (stage : RectangleStage grid) (hit : I → J → Bool) (strip : Finset I)
    (allColumns : Finset J) (q : Q) (i : I) (j : J) :
    grid.cell (grid.execute (stripWord stage hit strip allColumns) q) i j =
      if i ∈ strip ∧ j ∈ allColumns ∧ hit i j = true
      then stage.action (grid.cell q i j) else grid.cell q i j :=
  execute_stripWordUsing stage hit strip allColumns q i j _ (.refl _)

theorem stripWordUsing_length_le (stage : RectangleStage grid) (hit : I → J → Bool)
    (strip : Finset I) (allColumns : Finset J) (patterns : List (Finset I))
    (hpatterns : patterns.Perm strip.powerset.toList) :
    (stripWordUsing stage hit strip allColumns patterns).length ≤
      stage.columnCost * allColumns.card + (stage.fixed + stage.rowCost * strip.card) * 2 ^ strip.card := by
  let rect := fun rows => stage.word rows (columns hit strip allColumns rows)
  let cost := fun rows => stage.fixed + stage.rowCost * rows.card +
    stage.columnCost * (columns hit strip allColumns rows).card
  have h (l : List (Finset I)) : (l.map fun a => (rect a).length).sum ≤ (l.map cost).sum := by
    induction l with
    | nil => rfl
    | cons rows l ih => exact Nat.add_le_add (stage.length_le _ _) ih
  change (patterns.flatMap rect).length ≤ _
  rw [List.length_flatMap]
  refine (h _).trans ?_
  rw [(hpatterns.map cost).sum_eq, Finset.sum_map_toList]
  exact strip_cost_le hit strip allColumns _ _ _

theorem stripWord_length_le (stage : RectangleStage grid) (hit : I → J → Bool)
    (strip : Finset I) (allColumns : Finset J) :
    (stripWord stage hit strip allColumns).length ≤
      stage.columnCost * allColumns.card + (stage.fixed + stage.rowCost * strip.card) * 2 ^ strip.card :=
  stripWordUsing_length_le stage hit strip allColumns _ (.refl _)

/-- The rows with a common quotient by the strip width. -/
def stripRows (m w t : ℕ) : Finset (Fin m) :=
  univ.filter fun i => i.val / w = t

theorem stripRows_card_le (m w t : ℕ) (hw : 0 < w) : (stripRows m w t).card ≤ w := by
  calc
    (stripRows m w t).card ≤ (range w).card := ?_
    _ = w := card_range w
  apply card_le_card_of_injOn (fun i : Fin m => i.val % w)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ hw)
  · intro i hi j hj heq
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    change i.val % w = j.val % w at heq
    apply Fin.ext
    calc
      i.val = w * (i.val / w) + i.val % w := (Nat.div_add_mod _ _).symm
      _ = w * (j.val / w) + j.val % w := by rw [hi', hj', heq]
      _ = j.val := Nat.div_add_mod _ _

/-- Execute one stage on the whole square, strip by strip. -/
def stageWordUsing {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ)
    (patterns : Finset (Fin m) → List (Finset (Fin m))) : List M :=
  (List.range (m / w + 1)).flatMap fun t =>
    let rows := stripRows m w t
    stripWordUsing stage hit rows univ (patterns rows)

noncomputable def stageWord {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ) : List M :=
  stageWordUsing stage hit w (fun rows => rows.powerset.toList)

theorem execute_stageWordUsing {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ) (q : Q) (i j : Fin m)
    (patterns : Finset (Fin m) → List (Finset (Fin m)))
    (hpatterns : ∀ rows, (patterns rows).Perm rows.powerset.toList) :
    grid.cell (grid.execute (stageWordUsing stage hit w patterns) q) i j =
      if hit i j then stage.action (grid.cell q i j) else grid.cell q i j := by
  let active := fun t => decide (i.val / w = t) && hit i j
  have hword (t : ℕ) (_ : t ∈ List.range (m / w + 1)) (q' : Q) :
      grid.cell (grid.execute (stripWordUsing stage hit (stripRows m w t) univ
        (patterns (stripRows m w t))) q') i j =
        if active t then stage.action (grid.cell q' i j) else grid.cell q' i j := by
    rw [execute_stripWordUsing _ _ _ _ _ _ _ _ (hpatterns _)]
    simp [stripRows, active]
  have hu (t : ℕ) (_ : t ∈ List.range (m / w + 1)) (u : ℕ)
      (_ : u ∈ List.range (m / w + 1)) (ht : active t = true) (hu : active u = true) :
      t = u := by
    simp [active] at ht hu
    exact ht.1.symm.trans hu.1
  have hi : i.val / w < m / w + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  have ha : (List.range (m / w + 1)).any active = true ↔ hit i j = true := by
    simp only [List.any_eq_true, List.mem_range, active, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, _, hh⟩ => hh, fun hh => ⟨_, hi, rfl, hh⟩⟩
  unfold stageWordUsing
  rw [execute_unique _ _ active stage.action i j hword List.nodup_range hu]
  simp only [ha]

theorem execute_stageWord {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ) (q : Q) (i j : Fin m) :
    grid.cell (grid.execute (stageWord stage hit w) q) i j =
      if hit i j then stage.action (grid.cell q i j) else grid.cell q i j :=
  execute_stageWordUsing stage hit w q i j _ (fun _ => .refl _)

theorem stageWordUsing_length_le {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ) (hw : 0 < w)
    (patterns : Finset (Fin m) → List (Finset (Fin m)))
    (hpatterns : ∀ rows, (patterns rows).Perm rows.powerset.toList) :
    (stageWordUsing stage hit w patterns).length ≤
      (m / w + 1) * (stage.columnCost * m + (stage.fixed + stage.rowCost * w) * 2 ^ w) := by
  simp only [stageWordUsing, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (stage.columnCost * m + (stage.fixed + stage.rowCost * w) * 2 ^ w) ?_).trans ?_
  · intro d hd
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
    refine (stripWordUsing_length_le _ _ _ _ _ (hpatterns _)).trans ?_
    simp only [card_univ, Fintype.card_fin]
    have hs := stripRows_card_le m w t hw
    gcongr
  · simp

theorem stageWord_length_le {m : ℕ} {grid : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage grid) (hit : Fin m → Fin m → Bool) (w : ℕ) (hw : 0 < w) :
    (stageWord stage hit w).length ≤
      (m / w + 1) * (stage.columnCost * m + (stage.fixed + stage.rowCost * w) * 2 ^ w) :=
  stageWordUsing_length_le stage hit w hw _ (fun _ => .refl _)

end RectangleStage

end Rubik
