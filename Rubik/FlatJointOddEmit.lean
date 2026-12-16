module

public import Rubik.FlatJointEmit
public import Rubik.FlatJointOdd
import all Rubik.FlatFourChoiceOdd
import all Rubik.FlatFourChoiceStageSound
import all Rubik.FlatTernaryGroupedMoves
import all Rubik.FlatTernaryGroupedPatterns
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! Sorting the strips preserves the action on the odd board's cross.
A grouped word uses each selected row twice and each column once. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset RectangleStage Cube.StripEmission
open FourChoice.GroupedRAM
open Rubik.Flat.Ternary.GroupedRAM (run_column_list_perm run_of_equal_key rowPair_injective)

private theorem runWord_cross {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) {r : Run} (hr : r ∈ runs m keys)
    (q : State m) (i j : Coord m) (hc : i = none ∨ j = none) :
    execute ((runMoves enumerate hm false r).map liftMove) q i j =
      execute ((colWord (I := Fin m) false (r.columns m)).map liftMove) q i j := by
  let pairs := rowPairs enumerate (r.first / m)
  let rs : List (Coord m) := pairs.map some
  let columns := r.records.map fun k => (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m)
  let cs : List (Coord m) := columns.map fun c => some (c, false)
  have hn : pairs.Nodup := ((List.nodup_finRange _).filter _).map (rowPair_injective enumerate)
  have hnd : rs.Nodup := hn.map (Option.some_injective _)
  have hperm := run_column_list_perm (virtualBit enumerate hit) hm keys hp hr
  have hcd : cs.Nodup := (hperm.nodup_iff.mpr (nodup_toList _)).map (fun _ _ h =>
    congrArg Prod.fst (Option.some.inj h))
  have hcr (a : Coord m) : a ∈ cs ↔ ∃ c ∈ r.columns m, a = some (c, false) := by
    simp only [cs, List.mem_map]
    constructor
    · rintro ⟨c, hc', rfl⟩
      exact ⟨c, mem_toList.mp (hperm.mem_iff.mp hc'), rfl⟩
    · rintro ⟨c, hc', rfl⟩
      exact ⟨c, hperm.mem_iff.mpr (mem_toList.mpr hc'), rfl⟩
  have he : (runMoves enumerate hm false r).map liftMove =
      rs.map Move.row ++ cs.map Move.col ++ rs.map Move.row := by
    simp [runMoves, rowMoves, columnMoves, rs, cs, pairs, columns, liftMove, Function.comp_def]
  rw [he, execute_append, execute_append]
  rcases hc with rfl | rfl
  · have hf : (none : Coord m) ∉ rs := by simp [rs]
    rw [run_rows _ hnd, ite_eq_right hf, run_cols _ hcd, lift_colWord]
    simp [hcr, run_rows _ hnd, hf, reflect_none]
  · have hf : (none : Coord m) ∉ cs := by simp [cs]
    rw [run_rows _ hnd, lift_colWord]
    simp only [reflect_none]
    rw [run_cols _ hcd, ite_eq_right hf, run_rows _ hnd]
    by_cases h : i ∈ rs <;> simp [h, reflect_none]

private theorem sorted_pass_lift {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    (q : State m) :
    execute ((passMoves enumerate hm false keys).map liftMove) q =
      execute ((FourChoice.presentPass hit rows).map liftMove) q := by
  funext i j
  by_cases hc : i = none ∨ j = none
  · rcases hc with rfl | rfl
    · let G : Grid (Move m) (State m) Bool Unit (Coord m) :=
        ⟨execute, fun _ => rfl, execute_append, fun st _ c => st none c⟩
      let test (r : Run) := decide (∃ c ∈ r.columns m, j = some (c, false))
      have hany : (runs m keys).any test = true ↔ ∃ c : Fin m, j = some (c, false) := by
        simp only [List.any_eq_true, test, decide_eq_true_eq]
        constructor
        · rintro ⟨_, _, c, _, rfl⟩
          exact ⟨c, rfl⟩
        · rintro ⟨c, rfl⟩
          have hkey : stripRecord (virtualBit enumerate hit) c ∈ keys :=
            hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange c))
          rw [← runs_flatten m keys] at hkey
          obtain ⟨r, hr, hm'⟩ := List.mem_flatMap.mp hkey
          exact ⟨r, hr, c, (mem_columns (r := r) (j := c)).mpr
            ⟨_, hm', stripRecord_column (virtualBit enumerate hit) c⟩, rfl⟩
      have hu (r : Run) (hr : r ∈ runs m keys) (s : Run) (hs' : s ∈ runs m keys)
          (h₁ : test r = true) (h₂ : test s = true) : r = s := by
        obtain ⟨c, hc, hcr⟩ := of_decide_eq_true h₁
        obtain ⟨d, hd, hcs⟩ := of_decide_eq_true h₂
        have h : c = d := congrArg Prod.fst (Option.some.inj (hcr.symm.trans hcs))
        subst d
        rw [columns_eq enumerate hit hm keys hp hs hr] at hc
        rw [columns_eq enumerate hit hm keys hp hs hs'] at hd
        have he := ((mem_filter.mp hc).2).symm.trans ((mem_filter.mp hd).2)
        have hmask := (virtual_mask_eq enumerate hit _ _).mpr he
        rw [first_key (virtualBit enumerate hit) hm keys hp hr,
          first_key (virtualBit enumerate hit) hm keys hp hs'] at hmask
        exact run_of_equal_key keys hs hr hs' hmask
      have hn : (runs m keys).Nodup := (runs_masks_increasing m keys hs).imp
        (fun he h => he.ne (congrArg (fun r : Run => r.first / m) h))
      have hrun := execute_unique (grid := G) (runs m keys)
        (fun r => (runMoves enumerate hm false r).map liftMove) test (! ·) () j
        (fun r hr state => by
          change execute _ state none j = _
          rw [runWord_cross enumerate hit hm keys hp hr state none j (.inl rfl), lift_colWord]
          simp [test, reflect_none, G]) hn hu q
      simpa only [passMoves, List.map_flatMap, G, hany, four_choice_pass_centralRow] using hrun
    · have hfix : execute ((FourChoice.presentPass hit rows).map liftMove) q i none = q i none := by
        rw [FourChoice.presentPass, List.map_flatMap]
        apply run_grouped_fixes
        intro pat _ st
        exact four_choice_group_centralCol pat _ st i
      rw [hfix]
      unfold passMoves
      rw [List.map_flatMap]
      apply run_grouped_fixes
      intro r hr st
      rw [runWord_cross enumerate hit hm keys hp hr st i none (.inr rfl), lift_colWord]
      simp
  · cases i with
    | none => exact (hc (.inl rfl)).elim
    | some i =>
      cases j with
      | none => exact (hc (.inr rfl)).elim
      | some j =>
        have he : inner (execute ((passMoves enumerate hm false keys).map liftMove) q) =
            inner (execute ((FourChoice.presentPass hit rows).map liftMove) q) := by
          rw [execute_lift, execute_lift, execute_passMoves enumerate hit hm keys hp hs]
        have point := congrArg (fun o => color (o i.1 j.1) i.2 j.2) he
        rcases i with ⟨i, a⟩
        rcases j with ⟨j, b⟩
        cases a <;> cases b <;> exact point

open Rubik.Flat.FourChoice
open Rubik.Flat.JointRouting

private theorem stage_lift {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hit : Fin m → Fin m → Fin 4) (q : State m) :
    execute ((StageRAM.stageMoves hm hw hit false).map liftMove) q =
      execute ((FourChoice.phase hit w).map liftMove) q := by
  unfold StageRAM.stageMoves FourChoice.phase FourChoice.passPrefix
  generalize List.range (Sparse.oddStripCount m w) = ks
  induction ks generalizing q with
  | nil => rfl
  | cons i ks ih =>
    simp only [List.flatMap_cons, List.map_append, execute_append, ih]
    rw [StageRAM.stripMoves, sorted_pass_lift _ hit hm _ (StageRAM.keys_perm hw hit)
      (StageRAM.keys_sorted hw hit)]

theorem after_lift {m : ℕ} (w k : ℕ) (b : Bool) (q : State m) :
    execute ((Emit.afterWord m w k b).map liftMove) q =
      execute ((rowWord (J := Fin m) b (univ.filter fun i : Fin m => Emit.afterFlag w k i.val b)).map liftMove) q := by
  let rs : List (Coord m) := (Emit.afterRows m w k b).map fun i => some (i, b)
  have hnd : rs.Nodup := ((List.nodup_finRange m).filter _).map (fun _ _ he =>
    congrArg Prod.fst (Option.some.inj he))
  have he : (Emit.afterWord m w k b).map liftMove = rs.map Move.row := by
    simp [Emit.afterWord, rs, Function.comp_def, liftMove]
  funext i j
  rw [he, run_rows _ hnd, lift_rowWord]
  have hr : i ∈ rs ↔ ∃ r ∈ (univ : Finset (Fin m)).filter (fun i => Emit.afterFlag w k i.val b),
      i = some (r, b) := by
    simp only [rs, Emit.afterRows, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      mem_filter, mem_univ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
  simp [hr]

theorem execute_emit_lift {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (routes : Fin m → Fin m → Fin 2097152) (q : State m) :
    execute ((Emit.route hm hw routes).map liftMove) q =
      execute ((routeWord w routes).map liftMove) q := by
  unfold Emit.route routeWord
  generalize List.range 21 = ks
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.map_append, execute_append, ih]
    congr 1
    simp only [Emit.phase, phaseWord, List.map_append, execute_append,
      stage_lift, after_lift, Emit.afterFlag]
    rfl

end Rubik.Flat.Odd
