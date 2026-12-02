module

public import Rubik.Slotnet61DepthSupport
public import Rubik.Slotnet61LookaheadParameters
public import Rubik.Slotnet61LookaheadPolicy
public import Rubik.Slotnet61LookaheadPhysical
import Mathlib.Tactic

/-! A complemented stage encodes the rows that use its original false
branch. The emitted walk still executes the original physical stage. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Slotnet59 Network

/-- A word on the physical stages together with a proof of its action. -/
structure RoutingPolicy
    (options : List (Bool → Equiv.Perm (Fin 24 → Color)) := colorStages refinedOptions) where
  word : BalancedColoring → List Bool
  length_eq : ∀ q, (word q).length = 61
  sorts : ∀ q, evalOptions options (word q) q.val = orbitTarget

noncomputable def weightedPolicy : RoutingPolicy stages :=
  ⟨routeWord, routeWord_length, routeWord_sorts⟩

noncomputable def bitAt {options : List (Bool → Equiv.Perm (Fin 24 → Color))}
    (policy : RoutingPolicy options) (q : BalancedColoring) (t : OneTurnStage) : Bool :=
  (policy.word q)[(refinedStageNumber t).val]?.getD false

theorem bitAt_sorts (policy : RoutingPolicy) (q : BalancedColoring) :
    eval id (refinedStages.map fun t => colorOption t (bitAt policy q t)) q.val = orbitTarget := by
  unfold bitAt
  rw [refined_route_eval _ (policy.length_eq q)]
  exact policy.sorts q

noncomputable def choicesFor {m : ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (t : OneTurnStage) (e d : Fin (m + 1)) : Bool :=
  bitAt policy (reachableColoring e d scramble) t

set_option linter.concreteInstances false

variable [BlockBudget]

def rareChoice (i : Fin 61) (bit : Bool) : Bool := bit ^^ (parameters i).complement

private theorem restore_setting {m : ℕ} (i : Fin 61) (rows : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (col : Fin (m + 1)) :
    (if (parameters i).complement then rows.toFinset \ OneTurnStage.columnSetting rows
        (fun c r => rareChoice i (choice c r)) col
      else OneTurnStage.columnSetting rows (fun c r => rareChoice i (choice c r)) col) =
      OneTurnStage.columnSetting rows choice col := by
  ext r
  cases h : (parameters i).complement <;> cases hb : choice col r <;>
    simp [rareChoice, h, hb, OneTurnStage.columnSetting]

noncomputable def visitPatterns {m : ℕ} (i : Fin 61) (u : ℕ)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    List (Finset (Fin (m + 1))) :=
  (OneTurnStage.sparsePatterns rows cols (blockLimit i u)
    (fun c r => rareChoice i (choice c r))).map fun setting =>
      if (parameters i).complement then rows.toFinset \ setting else setting

theorem visitPatterns_complete {m : ℕ} (i : Fin 61) (u : ℕ)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool)
    (col : Fin (m + 1)) (hcol : col ∈ cols) :
    OneTurnStage.columnSetting rows choice col ∈ visitPatterns i u rows cols choice := by
  apply List.mem_map.mpr
  exact ⟨_, OneTurnStage.sparsePatterns_complete rows cols _ _ col hcol,
    restore_setting i rows choice col⟩

def heavies {m : ℕ} (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : List (Fin (m + 1)) :=
  OneTurnStage.heavyColumns rows cols (blockLimit i u) (fun c r => rareChoice i (choice c r))

noncomputable def emitStage {m : ℕ} (i : Fin 61) (u : ℕ)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    List (Move m) :=
  (refinedStageAt i).substripWord cols choice (fun block => visitPatterns i u block cols choice)
    (RowChunks.chunks (blockWidth i u) rows)

theorem emitStage_action {m : ℕ} (hm : 2 ≤ m) (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (emitStage i u rows cols choice) =
      eval permutation ((refinedStageAt i).stripWord rows cols choice) := by
  unfold emitStage
  apply OneTurnStage.substripWord_action hm _ (refinedSchedule.checked _ (refinedStageAt_mem i))
    (refined_column_form _ (refinedStageAt_mem i)) (refinedSchedule.idle _ (refinedStageAt_mem i))
    rows cols hr hc hr0 hc0 hdis
  · exact RowChunks.chunks_flatten _ (width_positive i hu) rows
  · intro block hb
    exact (RowChunks.mem_chunks _ _ _ hb).1.nodup hr
  · intro block _ col hcol
    exact visitPatterns_complete i u block cols choice col hcol

theorem emitStage_length {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    let blocks := RowChunks.chunks (blockWidth i u) rows
    (emitStage i u rows cols choice).length ≤
      (blocks.length + OneTurnStage.padding blocks.length) * cols.length +
        404 * (rows.length + blocks.length) +
        208 * (rows.length * 2 ^ (BlockBudget.bits * u) +
          (blocks.map fun b => b.length * (heavies i u b cols choice).length).sum) := by
  let blocks := RowChunks.chunks (blockWidth i u) rows
  have h := stage_length_of_pattern_count_of (refinedStageAt i) (refinedStage_limits i) cols blocks choice
    (fun block => visitPatterns i u block cols choice) (2 ^ (BlockBudget.bits * u))
    (fun b => (heavies i u b cols choice).length) (by
      intro b hb
      have hblock := RowChunks.mem_chunks _ _ _ hb
      rw [visitPatterns, List.length_map, OneTurnStage.sparsePatterns_length _ _
        (hblock.1.nodup hr)]
      exact Nat.add_le_add_right (pattern_count_le i u b.length hblock.2) _)
  rw [show blocks.flatten = rows from RowChunks.chunks_flatten _ (width_positive i hu) rows] at h
  exact h

noncomputable def emitStrip {m : ℕ} (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  refinedStages.flatMap fun t => emitStage (refinedStageNumber t) u rows cols (choice t)

theorem emitStrip_action {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (emitStrip u rows cols choice) =
      eval permutation (refinedSchedule.runStrip rows cols choice) := by
  change eval permutation (refinedStages.flatMap _) = eval permutation (refinedStages.flatMap _)
  apply OneTurnSchedule.eval_flatMap_congr
  intro t ht
  rw [emitStage_action hm _ hu rows cols hr hc hr0 hc0 hdis, refinedStageAt_refinedStageNumber t ht]

noncomputable def emitGrid {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : List (Move m) :=
  (partitionStrips D W).flatMap fun (rows, cols) => emitStrip u rows cols choice

theorem emitGrid_action {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    eval permutation (emitGrid u W D choice) =
      eval permutation (refinedSchedule.plan (partitionStrips D W) choice) := by
  apply OneTurnSchedule.eval_flatMap_congr
  intro pair hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  let S := stripRowsWithin D W k
  exact emitStrip_action hm hu _ _ (depthList_nodup S) (depthList_nodup (D \ S))
    (depthList_nonzero S) (depthList_nonzero (D \ S))
    (OneTurnSchedule.disjoint_depths S (D \ S) disjoint_sdiff) choice

/-- The compiled grid reads and changes each orbit independently. -/
theorem emitGrid_cell {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (q : State m) (i j : Fin m) (hne : i ≠ j) :
    faceIndex ∘ orbitColor j.succ i.succ (execute (emitGrid u W D choice) q) =
      if i ∈ D ∧ j ∈ D ∧ i.val / W ≠ j.val / W then
        eval id (refinedSchedule.stages.map fun t => colorOption t (choice t j.succ i.succ))
          (faceIndex ∘ orbitColor j.succ i.succ q)
      else faceIndex ∘ orbitColor j.succ i.succ q := by
  have h := refinedSchedule.execute_partitionStrips (w := W) D choice q i j hne
  simpa only [execute, ← emitGrid_action hm hu W D choice] using h

set_option maxRecDepth 4096 in
theorem emitGrid_sorts {m : ℕ} (policy : RoutingPolicy) (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (scramble : List (Move m)) (i j : Fin m)
    (hi : i ∈ D) (hj : j ∈ D) (hdiff : i.val / W ≠ j.val / W) :
    orbitColor j.succ i.succ
      (execute (emitGrid u W D (choicesFor policy scramble)) (execute scramble solved)) =
      orbitColor j.succ i.succ solved := by
  have hne : i ≠ j := fun h => hdiff (congrArg (fun k : Fin m => k.val / W) h)
  have h := emitGrid_cell hm hu W D (choicesFor policy scramble) (execute scramble solved) i j hne
  rw [ite_eq_left ⟨hi, hj, hdiff⟩] at h
  have hs := bitAt_sorts policy (reachableColoring j.succ i.succ scramble)
  have hc : (reachableColoring j.succ i.succ scramble).val =
      faceIndex ∘ orbitColor j.succ i.succ (execute scramble solved) := rfl
  have hbits (t : OneTurnStage) : bitAt policy (reachableColoring j.succ i.succ scramble) t =
      choicesFor policy scramble t j.succ i.succ := rfl
  simp only [hbits, hc] at hs
  rw [show refinedSchedule.stages = refinedStages from rfl, hs,
    ← labeled_solved_orbit j.succ i.succ] at h
  funext k
  exact faceIndex_injective (congrFun h k)

theorem emitGrid_fixes_oneDepth {m : ℕ} (hm : 2 ≤ m) {u : ℕ} (hu : 0 < u) (W : ℕ)
    (D : Finset (Fin m)) (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
    eval permutation (emitGrid u W D choice) s = s := by
  rw [emitGrid_action hm hu W D choice]
  exact refinedSchedule.partitionStrips_fixes_oneDepth (w := W) D (by omega) choice i s hs


theorem emitGrid_avoids {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool)
    (i : Fin m) (hi : i ∉ D) : ∀ v ∈ emitGrid u W D choice, v.2.1.1 ≠ i.succ := by
  intro v hv
  obtain ⟨pair, hp, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨t, _, hv⟩ := List.mem_flatMap.mp hv
  exact substripWord_avoids_of i.succ i.succ_ne_zero _ _
    (fun h => hi (mem_inter.mp ((mem_depthList _ i).mp h)).2)
    (fun h => hi (mem_sdiff.mp ((mem_depthList _ i).mp h)).1) _ _ _ _ v hv

end Rubik.Cube.Slotnet61.Lookahead
