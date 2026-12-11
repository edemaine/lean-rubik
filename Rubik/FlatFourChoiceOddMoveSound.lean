module

import all Rubik.FlatTernaryGroupedMoves
public import Rubik.FlatFourChoiceEvenRAM
public import Rubik.FlatFourChoiceDeterministicOdd
import all Rubik.FlatFourChoiceGroupedMoves
import all Rubik.FlatFourChoiceGroupedPatterns
import all Rubik.FlatTernaryGroupedPatterns
import all Rubik.FlatFourChoiceStageSound
import all Rubik.FlatFourChoiceMovePlan
import all Rubik.FlatFourChoiceOdd
import all Rubik.FlatSparseOdd
import all Rubik.FlatConjugatedOdd
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! The reordering of the emitted words also preserves their effect on
the central cross of an odd flat board. -/

@[expose] public section

namespace Rubik.Flat.Odd.FourChoiceRAM

open Rubik.Flat.Ternary.GroupedRAM (run_column_list_perm run_of_equal_key)

open Finset
open FourChoice FourChoice.GroupedRAM
open Cube.StripEmission

private theorem lift_rows_perm {m : ℕ} {a b : List (Fin m × Bool)} (h : a.Perm b)
    (q : State m) :
    execute ((rowMoves a).map liftMove) q = execute ((rowMoves b).map liftMove) q := by
  unfold execute rowMoves
  simp only [List.map_map, List.foldl_map]
  apply h.foldl_eq' _ q
  intro x _ y _ state
  funext i j
  simp only [Function.comp_apply, liftMove, applyMove]
  split_ifs <;> rfl

private theorem lift_cols_perm {m : ℕ} {a b : List (Fin m)} (h : a.Perm b) (s : Bool)
    (q : State m) :
    execute ((a.map fun j => Flat.Move.col j s).map liftMove) q =
      execute ((b.map fun j => Flat.Move.col j s).map liftMove) q := by
  unfold execute
  simp only [List.map_map, List.foldl_map]
  apply h.foldl_eq' _ q
  intro x _ y _ state
  funext i j
  simp only [Function.comp_apply, liftMove, applyMove]
  split_ifs <;> rfl

private theorem lift_run {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) {r : Run} (hr : r ∈ runs m keys)
    (side : Bool) (q : State m) :
    execute ((runMoves enumerate hm side r).map liftMove) q =
      execute ((groupSide side (columnPattern hit rows (representative hm r)) (r.columns m)).map liftMove) q := by
  let pat := columnPattern hit rows (representative hm r)
  let low := (rowsUsing pat 0).toList.map fun i => (i, false)
  let high := (rowsUsing pat 1).toList.map fun i => (i, true)
  let selected := rowPairs enumerate (r.first / m)
  have hpairs : selected.Perm (low ++ high) := by
    have hkey := first_key (virtualBit enumerate hit) hm keys hp hr
    change (rowPairs enumerate (r.first / m)).Perm (canonicalRows pat)
    rw [← hkey]
    exact rowPairs_perm enumerate hit (representative hm r)
  have before (st : State m) :
      execute ((rowMoves selected).map liftMove) st =
        execute ((rowWord true (rowsUsing pat 1)).map liftMove)
          (execute ((rowWord false (rowsUsing pat 0)).map liftMove) st) := by
    simpa [rowMoves, low, high, rowWord, List.map_append, List.map_map, Function.comp_def]
      using lift_rows_perm hpairs st
  have after (st : State m) :
      execute ((rowMoves selected).map liftMove) st =
        execute ((rowWord false (rowsUsing pat 0)).map liftMove)
          (execute ((rowWord true (rowsUsing pat 1)).map liftMove) st) := by
    simpa [rowMoves, low, high, rowWord, List.map_append, List.map_map, Function.comp_def]
      using lift_rows_perm (hpairs.trans List.perm_append_comm) st
  have column (st : State m) :
      execute ((columnMoves hm side r).map liftMove) st =
        execute ((colWord side (r.columns m)).map liftMove) st := by
    simpa only [columnMoves, colWord, List.map_map, Function.comp_def] using
      lift_cols_perm (run_column_list_perm (virtualBit enumerate hit) hm keys hp hr) side st
  change execute ((rowMoves selected ++ columnMoves hm side r ++ rowMoves selected).map liftMove) q = _
  simp only [groupSide, Conjugated.groupWord, List.map_append, execute_append]
  rw [after, column, before]

private theorem lift_groupSide_centralCol {m : ℕ} {rows : Finset (Fin m)}
    (side : Bool) (pat : Pattern rows) (cols : Finset (Fin m)) (q : State m) (i : Coord m) :
    execute ((groupSide side pat cols).map liftMove) q i none = q i none := by
  by_cases h : ∃ r ∈ rowsUsing pat 0, i = some (r, false) <;>
    simp [groupSide, lift_rowWord, conjugated_group_centralCol, h]

private theorem lift_groupSide_centralRow {m : ℕ} {rows : Finset (Fin m)}
    (side : Bool) (pat : Pattern rows) (cols : Finset (Fin m)) (q : State m) (j : Coord m) :
    execute ((groupSide side pat cols).map liftMove) q none j =
      if ∃ c ∈ cols, j = some (c, side) then !(q none j) else q none j := by
  simp [groupSide, lift_rowWord, conjugated_group_centralRow]

theorem lift_pass_centralCol {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (s : Bool)
    (q : State m) (i : Coord m) :
    execute ((passMoves enumerate hm s keys).map liftMove) q i none = q i none := by
  simp only [passMoves, List.map_flatMap]
  apply run_grouped_fixes
  intro r hr st
  rw [lift_run enumerate hit hm keys hp hr]
  exact lift_groupSide_centralCol _ _ _ _ _


theorem lift_pass_centralRow {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    (s : Bool) (q : State m) (j : Coord m) :
    execute ((passMoves enumerate hm s keys).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, s) then !(q none j) else q none j := by
  let G : Grid (Move m) (State m) Bool Unit (Coord m) :=
    ⟨execute, fun _ => rfl, execute_append, fun st _ c => st none c⟩
  let bits := virtualBit enumerate hit
  let test (r : Run) := decide (∃ c ∈ r.columns m, j = some (c, s))
  have hExists : (runs m keys).any test = true ↔ ∃ c : Fin m, j = some (c, s) := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨r, _, h⟩
      obtain ⟨c, _, he⟩ := of_decide_eq_true h
      exact ⟨c, he⟩
    · rintro ⟨c, rfl⟩
      have hk : stripRecord bits c ∈ keys := hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange c))
      rw [← runs_flatten m keys] at hk
      obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.mp hk
      exact ⟨r, hr, decide_eq_true ⟨c, (mem_columns (r := r) (j := c)).mpr
        ⟨_, hmem, stripRecord_column bits c⟩, rfl⟩⟩
  have hUnique (r : Run) (hr : r ∈ runs m keys) (t : Run) (ht : t ∈ runs m keys)
      (h₁ : test r = true) (h₂ : test t = true) : r = t := by
    obtain ⟨c, hc, hce⟩ := of_decide_eq_true h₁
    obtain ⟨d, hd, hde⟩ := of_decide_eq_true h₂
    have he : c = d := congrArg Prod.fst (Option.some.inj (hce.symm.trans hde))
    subst d
    rw [columns_eq enumerate hit hm keys hp hs hr] at hc
    rw [columns_eq enumerate hit hm keys hp hs ht] at hd
    have hpat := ((mem_filter.mp hc).2).symm.trans (mem_filter.mp hd).2
    have hmask := (virtual_mask_eq enumerate hit _ _).mpr hpat
    rw [first_key bits hm keys hp hr, first_key bits hm keys hp ht] at hmask
    exact run_of_equal_key keys hs hr ht hmask
  have hn : (runs m keys).Nodup := (runs_masks_increasing m keys hs).imp
    (fun he h => he.ne (congrArg (fun r : Run => r.first / m) h))
  have he := RectangleStage.execute_unique (grid := G) (runs m keys)
    (fun r => (runMoves enumerate hm s r).map liftMove) test (! ·) () j
    (by
      intro r hr st
      change execute _ st none j = _
      rw [lift_run enumerate hit hm keys hp hr, lift_groupSide_centralRow]
      simp [test, G])
    hn hUnique q
  simpa only [passMoves, List.map_flatMap, G, hExists, id_eq] using he

private theorem stage_centralCol {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 4) (side : Bool) (q : State m) (i : Coord m) :
    execute ((StageRAM.stageMoves hm hw hit side).map liftMove) q i none = q i none := by
  simp only [StageRAM.stageMoves, List.map_flatMap]
  apply run_grouped_fixes
  intro t _ st
  exact lift_pass_centralCol (StageRAM.rowOrder (t := t) hw) hit hm _
    (StageRAM.keys_perm hw hit) side st i

private theorem stage_centralRow {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 4) (side : Bool) (q : State m) (j : Coord m) :
    execute ((StageRAM.stageMoves hm hw hit side).map liftMove) q none j =
      if ∃ c : Fin m, j = some (c, side) then !(q none j) else q none j := by
  let E : Prop := ∃ c : Fin m, j = some (c, side)
  have h (n : ℕ) : execute (((List.range n).flatMap (StageRAM.stripMoves hm hw hit side)).map liftMove) q none j =
      if Conjugated.parity n = true ∧ E then !(q none j) else q none j := by
    induction n with
    | zero => simp [Conjugated.parity, execute]
    | succ n ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, execute_append]
      have he := lift_pass_centralRow (StageRAM.rowOrder (t := n) hw) hit hm _
        (StageRAM.keys_perm hw hit) (StageRAM.keys_sorted hw hit) side
        (execute (((List.range n).flatMap (StageRAM.stripMoves hm hw hit side)).map liftMove) q) j
      change execute ((StageRAM.stripMoves hm hw hit side n).map liftMove)
        (execute (((List.range n).flatMap (StageRAM.stripMoves hm hw hit side)).map liftMove) q) none j = _ at he
      rw [he, ih, Conjugated.parity_succ]
      by_cases hx : E <;> cases Conjugated.parity n <;> simp [E] at hx ⊢ <;> simp [hx]
  simpa only [StageRAM.stageMoves, Sparse.parity_oddStripCount, true_and, E] using h (Sparse.oddStripCount m w)


private theorem lift_scan {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (s : MovePlan.Scan)
    (q : State m) :
    execute ((MovePlan.scanMoves pick u s).map liftMove) q =
      execute ((MovePlan.canonicalScan pick u s).map liftMove) q := by
  cases s with
  | rows a =>
    have hp := MovePlan.filter_perm (fun i => decide (pick i = a))
    have hpair := hp.map (fun i => (i, false))
    unfold MovePlan.scanMoves
    rw [show MovePlan.eligible pick u (.rows a) = (fun i => decide (pick i = a)) from rfl]
    simpa [rowMoves, rowWord, List.map_map, Function.comp_def, MovePlan.move, MovePlan.canonicalScan]
      using lift_rows_perm hpair q
  | cols b =>
    have hp : (List.finRange m).Perm (univ : Finset (Fin m)).toList := by
      simpa using MovePlan.filter_perm (fun (_ : Fin m) => true)
    change execute ((((List.finRange m).filter fun _ => true).map fun i => Flat.Move.col i b).map liftMove) q =
      execute ((colWord b univ).map liftMove) q
    simpa [colWord] using lift_cols_perm hp b q
  | middle =>
    have hp := MovePlan.filter_perm (fun (i : Fin m) => Conjugated.parity (i.val / wide u))
    have hpair := hp.map (fun i => (i, false))
    unfold MovePlan.scanMoves
    rw [show MovePlan.eligible pick u .middle = (fun i => Conjugated.parity (i.val / wide u)) from rfl]
    simpa [MovePlan.move, MovePlan.canonicalScan, rowMoves, rowWord, oddRows, List.map_map, Function.comp_def]
      using lift_rows_perm hpair q

private theorem lift_plan {m : ℕ} (pick : Fin m → Fin 12) (u : ℕ) (plan : List MovePlan.Scan)
    (q : State m) :
    execute ((MovePlan.planMoves pick u plan).map liftMove) q =
      execute ((plan.flatMap (MovePlan.canonicalScan pick u)).map liftMove) q := by
  induction plan generalizing q with
  | nil => rfl
  | cons s sr ih =>
    simp only [MovePlan.planMoves, List.flatMap_cons, List.map_append, execute_append, lift_scan]
    exact ih _

private theorem emitted_cross {m u : ℕ} (hm : 0 < m) (hu : 0 < u)
    (board : Board (Fin m) (Fin m)) (q : State m) (i j : Coord m) (h : i = none ∨ j = none) :
    execute ((EmitRAM.moveWord board hm hu).map liftMove) q i j =
      execute ((Deterministic.solve board hu).map liftMove) q i j := by
  rcases h with rfl | rfl
  · simp only [EmitRAM.moveWord, Deterministic.solve, Deterministic.route, List.map_append, execute_append,
      lift_plan, MovePlan.canonical_preparation, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, MovePlan.canonicalScan, stage_centralRow,
      phase_centralRow, four_choice_phase_centralRow, lift_rowWord]
  · simp only [EmitRAM.moveWord, Deterministic.solve, Deterministic.route, List.map_append, execute_append,
      lift_plan, MovePlan.canonical_preparation, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, MovePlan.canonicalScan, stage_centralCol, phase_centralCol,
      four_choice_phase_centralCol, lift_rowWord, reflect_none]

/-- A lifted emitted solution solves the odd board, including the central
cross, after the same compensating prefix as the deterministic solver. -/
theorem execute_lift_emitted {m u : ℕ} (q : State m) (hm : 0 < m) (hu : 0 < u) (hu64 : 64 ≤ u)
    (hv : ∀ i j, valid (fourChoiceInput q u i j) = true) :
    execute (fourChoiceLift q u (EmitRAM.moveWord (fourChoiceInput q u) hm hu)) q =
      (fun _ _ => false) := by
  let body := EmitRAM.moveWord (fourChoiceInput q u) hm hu
  let start := execute ((fourChoiceShift u).map liftMove) (execute (crossPrep q) q)
  have hsolve := (Deterministic.solveOdd_spec q hu hu64 hv).1
  funext i j
  rw [fourChoiceLift, execute_append, execute_append]
  by_cases h : i = none ∨ j = none
  · have hc := emitted_cross hm hu (fourChoiceInput q u) start i j h
    apply hc.trans
    simpa only [Deterministic.solveOdd, fourChoiceLift, execute_append, start] using
      congrFun (congrFun hsolve i) j
  · have he : inner (execute (body.map liftMove) start) = (fun _ _ => solved) := by
      rw [execute_lift]
      exact EmitRAM.execute_moveWord _ hm hu hv
    rcases i with _ | ⟨i, a⟩
    · exact (h (.inl rfl)).elim
    rcases j with _ | ⟨j, b⟩
    · exact (h (.inr rfl)).elim
    have hp := congrArg (fun o : Board (Fin m) (Fin m) => color (o i j) a b) he
    cases a <;> cases b <;> exact hp

end Rubik.Flat.Odd.FourChoiceRAM
