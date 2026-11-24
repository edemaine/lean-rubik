module

public import Rubik.CenterCycles
public import Rubik.ExceptionalBatch
public meta import Rubik.CenterCycles
public meta import Rubik.ExceptionalBatch
import Rubik.BatchUndo
import Mathlib.Tactic

/-! Reference certificates for cycling only a single shared-depth center orbit. -/

@[expose] public section

namespace Rubik.Cube

def diagonalSeeds : List (List (Move 2)) :=
  representatives.take 4 ++ representatives.drop 5 ++
    [unpackReferenceWord 8 0x97406a950046, oppositeDiagonalSeed]

def diagonalWire (i : Fin 24) : Sticker 1 := speffz 1 1 i

def diagonalIndex (s : Sticker 1) (fallback : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? (fun j => (diagonalWire j).val == s.val)).getD fallback

def diagonalAction (p : Equiv.Perm (Sticker 1)) (i : Fin 24) : Fin 24 :=
  diagonalIndex (p (diagonalWire i)) i

def diagonalCycleWord (t : CenterTriple) : List (Move 2) :=
  let code := centerRecipeCode diagonalRecipeRows t.1 t.2.1 t.2.2
  if code = 0 then [] else centerRecipeWord diagonalSeeds code

def diagonalCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  usableCenterTriples.foldr (fun t table => table.insert t (diagonalCycleWord t)) ∅

def onDiagonal (s : Sticker 1) : Bool :=
  (List.finRange 24).any fun i => s.val == (diagonalWire i).val

def properReferenceSubsets : List (List (Fin 3)) := [[], [1], [2]]

def checkDiagonal (t : CenterTriple) (w : List (Move 2)) : Bool :=
  let p := cycle t.1 t.2.1 t.2.2
  let active := batchWord (m := 1) [1] [1] w
  decide (w.length ≤ 12) &&
  ((List.finRange 24).all (fun i =>
    (eval permutation active (diagonalWire i)).val == (diagonalWire (p i)).val) &&
  (((moved active).filter fun s => onDiagonal s = false).card == 0 &&
  ((moved (batchWord (m := 1) [] [] w)).card == 0 &&
  properReferenceSubsets.all (fun depths => (List.finRange 24).all fun i =>
    (eval permutation (batchWord depths depths w) (speffz 1 2 i)).val == (speffz 1 2 i).val))))

private def DiagonalCycleAction (w : List (Move 2)) (p : Equiv.Perm (Fin 24)) : Prop :=
  (∀ i, eval permutation (batchWord [1] [1] w) (diagonalWire i) = diagonalWire (p i)) ∧
  (∀ s : Sticker 1, (∀ i, diagonalWire i ≠ s) →
    eval permutation (batchWord [1] [1] w) s = s) ∧
  (eval permutation (batchWord (m := 1) [] [] w) = 1) ∧
  ∀ ds ∈ properReferenceSubsets, ∀ i,
    eval permutation (batchWord ds ds w) (speffz 1 2 i) = speffz 1 2 i

private theorem onDiagonal_false_iff (s : Sticker 1) :
    onDiagonal s = false ↔ ∀ i, diagonalWire i ≠ s := by
  simp only [← Bool.not_eq_true, onDiagonal, List.any_eq_true, List.mem_finRange,
    true_and, beq_iff_eq]
  push Not
  exact ⟨fun h i he => h i (congrArg Subtype.val he.symm),
    fun h i he => h i (Subtype.ext he.symm)⟩

private theorem moved_card_zero_iff {m : Nat} (w : List (Move m)) :
    (moved w).card = 0 ↔ eval permutation w = 1 := by
  have h := moved_filter_zero_iff w (fun _ => True)
  simp only [Finset.filter_true, forall_true_left] at h
  refine h.trans ⟨?_, fun h => fun s => congrArg (fun e : Equiv.Perm (Sticker m) => e s) h⟩
  intro hs
  apply Equiv.ext
  intro s
  exact hs s

private theorem checkDiagonal_iff (t : CenterTriple) (w : List (Move 2)) :
    checkDiagonal t w = true ↔
      w.length ≤ 12 ∧ DiagonalCycleAction w (cycle t.1 t.2.1 t.2.2) := by
  simp only [checkDiagonal, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_finRange, true_implies, moved_filter_zero_iff,
    onDiagonal_false_iff, DiagonalCycleAction, Subtype.ext_iff, moved_card_zero_iff]

private theorem orbit_conj_on {P : Type} (wire : Fin 24 → P)
    (f g q : Equiv.Perm P) (p r : Equiv.Perm (Fin 24))
    (hq : ∀ i, q (wire i) = wire (r i)) (hconj : q * f = g * q)
    (hf : ∀ i, f (wire i) = wire (p i)) (i : Fin 24) :
    g (wire i) = wire ((r * p * r⁻¹) i) := by
  let j := r.symm i
  have hj : r j = i := r.apply_symm_apply i
  have he := congrArg (fun s : Equiv.Perm P => s (wire j)) hconj.symm
  change g (q (wire j)) = q (f (wire j)) at he
  rw [hq, hf, hq, hj] at he
  exact he

private theorem orbit_conj_off {P : Type} (wire : Fin 24 → P)
    (f g q : Equiv.Perm P) (r : Equiv.Perm (Fin 24))
    (hq : ∀ i, q (wire i) = wire (r i)) (hconj : q * f = g * q)
    (hf : ∀ s, (∀ i, wire i ≠ s) → f s = s)
    (s : P) (hs : ∀ i, wire i ≠ s) : g s = s := by
  obtain ⟨t, rfl⟩ := q.surjective s
  have hat (i) : wire i ≠ t := by
    intro h
    apply hs (r i)
    rw [← hq, h]
  have h := congrArg (fun e : Equiv.Perm P => e t) hconj.symm
  change g (q t) = q (f t) at h
  simpa only [hf t hat] using h

private theorem diagAction_conj (w v : List (Move 2)) (p r : Equiv.Perm (Fin 24))
    (q1 : Equiv.Perm (Sticker 1)) (q2 : Equiv.Perm (Sticker 2))
    (h1 : ∀ i, q1 (diagonalWire i) = diagonalWire (r i))
    (h2 : ∀ i, q2 (speffz 1 2 i) = speffz 1 2 (r i))
    (active : q1 * eval permutation (batchWord [1] [1] w) =
      eval permutation (batchWord [1] [1] v) * q1)
    (quiet : q1 * eval permutation (batchWord [] [] w) =
      eval permutation (batchWord [] [] v) * q1)
    (centers : ∀ ds ∈ properReferenceSubsets, q2 * eval permutation (batchWord ds ds w) =
      eval permutation (batchWord ds ds v) * q2)
    (h : DiagonalCycleAction w p) :
    DiagonalCycleAction v (r * p * r⁻¹) := by
  refine ⟨orbit_conj_on _ _ _ _ p r h1 active h.1,
    orbit_conj_off _ _ _ _ r h1 active h.2.1, ?_, ?_⟩
  · rw [h.2.2.1, mul_one, ← one_mul q1] at quiet
    exact mul_right_cancel quiet.symm
  · intro ds hd i
    have hfix (j : Fin 24) := h.2.2.2 ds hd j
    have he := orbit_conj_on (speffz (m := 2) 1 2) _ _ q2 1 r h2 (centers ds hd) hfix i
    simpa using he

private theorem diagonalCycleAction_rotate (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (axes : List Axis) (h : DiagonalCycleAction w p) :
    DiagonalCycleAction (w.map (rotateMoveWord axes))
      (frameCenterWord axes * p * (frameCenterWord axes)⁻¹) :=
  diagAction_conj _ _ p _ (frameWord axes) (frameWord axes)
    (frameWord_speffz 1 1 axes) (frameWord_speffz 1 2 axes)
    (frameWord_batch axes [1] [1] w) (frameWord_batch axes [] [] w)
    (fun ds _ => frameWord_batch axes ds ds w) h

private theorem properDepths_length (ds : List (Fin 3)) (hd : ds ∈ properReferenceSubsets) :
    ds.length ≤ 1 := by
  simp [properReferenceSubsets] at hd
  rcases hd with rfl | rfl | rfl <;> decide

private theorem properDepths_nodup (ds : List (Fin 3)) (hd : ds ∈ properReferenceSubsets) :
    ds.Nodup := by
  simp [properReferenceSubsets] at hd
  rcases hd with rfl | rfl | rfl <;> decide

private theorem diagonalCycleAction_undo (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : DiagonalCycleAction w p) :
    DiagonalCycleAction (undo inverse w) p⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [eval_batchWord_undo _ _ (by simp) (by simp)]
    have he := h.1 (p.symm i)
    rw [Equiv.apply_symm_apply] at he
    exact (Equiv.symm_apply_eq _).mpr he.symm
  · intro s hs
    rw [eval_batchWord_undo _ _ (by simp) (by simp)]
    exact (Equiv.symm_apply_eq _).mpr (h.2.1 s hs).symm
  · rw [eval_batchWord_undo _ _ (by simp) (by simp), h.2.2.1, inv_one]
  · intro ds hd i
    rw [eval_batchWord_undo _ _ (properDepths_nodup _ hd) (properDepths_nodup _ hd)]
    exact (Equiv.symm_apply_eq _).mpr (h.2.2.2 ds hd i).symm

private theorem diagonalCycleAction_merge (w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (h : DiagonalCycleAction w p) : DiagonalCycleAction (mergeSliceTurns w) p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    rw [eval_batchWord_mergeSliceTurns _ _ (by simp) (by simp)]
    exact h.1 i
  · intro s hs
    rw [eval_batchWord_mergeSliceTurns _ _ (by simp) (by simp)]
    exact h.2.1 s hs
  · rw [eval_batchWord_mergeSliceTurns _ _ (by simp) (by simp)]
    exact h.2.2.1
  · intro ds hd i
    rw [eval_batchWord_mergeSliceTurns _ _ (properDepths_length _ hd) (properDepths_length _ hd)]
    exact h.2.2.2 ds hd i

private theorem batchWord_outer {m : Nat} (rows cols : List (Fin (m + 1)))
    (f : Fin 3 → Fin (m + 1)) (hf : f 0 = 0)
    (u : List (Move 2)) (hu : ∀ turn ∈ u, turn.2.1.1 = 0) :
    batchWord rows cols u = u.map (mapMove f) := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    have hv := hu v (by simp)
    rw [show batchWord rows cols (v :: u) = expandReferenceTurn rows cols v ++ batchWord rows cols u from rfl]
    rw [ih (fun x hx => hu x (List.mem_cons_of_mem _ hx))]
    rcases v with ⟨a, ⟨d, side⟩, q⟩
    change d = 0 at hv
    subst d
    simp [expandReferenceTurn, depthsFor, layerWord, mapMove, mapCoord, hf]

private theorem centerWordPermutation_apply_diag (u : List (Move 2))
    (hu : ∀ turn ∈ u, turn.2.1.1 = 0) (i : Fin 24) :
    eval permutation (u.map (mapMove (instantiateDepth (m := 1) 1 1))) (diagonalWire i) =
      diagonalWire (centerWordPermutation u i) := by
  have hd (d : Fin 3) : instantiateDepth (m := 1) 1 1 d = 0 → d = 0 := by
    fin_cases d <;> decide
  have h := mapSticker_word (instantiateDepth (m := 1) 1 1) rfl u (fun t ht d he => by
    rw [hu t ht]
    exact hd d (by simpa only [hu t ht, show instantiateDepth (m := 1) 1 1 0 = 0 by rfl] using he)) (speffz (m := 2) 1 2 i)
  rw [centers_on_orbit_reference, mapSpeffz, mapSpeffz] at h
  exact h.symm

private theorem diagonalCycleAction_setup (u w : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (hu : ∀ turn ∈ u, turn.2.1.1 = 0) (h : DiagonalCycleAction w p) :
    DiagonalCycleAction (undo inverse u ++ w ++ u)
      (centerWordPermutation u * p * (centerWordPermutation u)⁻¹) := by
  let q := eval permutation (u.map (mapMove (instantiateDepth (m := 1) 1 1)))
  have hc {m : Nat} (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hs : cols.Nodup) :
      eval permutation (batchWord rows cols u) * eval permutation (batchWord rows cols w) =
        eval permutation (batchWord rows cols (undo inverse u ++ w ++ u)) *
          eval permutation (batchWord rows cols u) := by
    have hshape : batchWord rows cols (undo inverse u ++ w ++ u) =
        batchWord rows cols (undo inverse u) ++ batchWord rows cols w ++ batchWord rows cols u := by
      simp only [batchWord, List.flatMap_append]
    rw [hshape, eval_append, eval_append, eval_batchWord_undo rows cols hr hs]
    group
  refine diagAction_conj _ _ p _ q (eval permutation u)
    (centerWordPermutation_apply_diag u hu) (centers_on_orbit_reference u) ?_ ?_ ?_ h
  · have he := hc ([1] : List (Fin 2)) [1] (by simp) (by simp)
    simpa only [batchWord_outer [1] [1] (instantiateDepth (m := 1) 1 1) rfl u hu, q] using he
  · have he := hc ([] : List (Fin 2)) [] (by simp) (by simp)
    simpa only [batchWord_outer [] [] (instantiateDepth (m := 1) 1 1) rfl u hu, q] using he
  · intro ds hd
    have he := hc ds ds (properDepths_nodup _ hd) (properDepths_nodup _ hd)
    have hId : mapMove (id : Fin 3 → Fin 3) = id := by
      funext t
      rcases t with ⟨a, ⟨c,s⟩, q⟩
      rfl
    simpa only [batchWord_outer ds ds id rfl u hu, hId, List.map_id] using he

private theorem centerRecipeSetup_outer (code : Nat) :
    ∀ t ∈ centerRecipeSetup code, t.2.1.1 = 0 := by
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  rfl

private def diagonalSeedTriples : Vector CenterTriple 14 := #v[
  (2, 11, 10), (2, 23, 22), (0, 2, 12), (0, 22, 2),
  (2, 17, 10), (13, 22, 17), (4, 13, 15), (3, 10, 11),
  (3, 22, 23), (1, 3, 5), (1, 23, 3), (3, 16, 11),
  (4, 23, 16), (4, 6, 13)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem diagonalSeeds_check (i : Fin 14) :
    checkDiagonal diagonalSeedTriples[i] (centerSeedWord diagonalSeeds i) = true := by
  fin_cases i <;> decide +kernel

private theorem diagonalSeedTriple_distinct (i : Fin 14) :
    let t := diagonalSeedTriples[i]
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem diagonalRecipeWord_action (code : Nat) :
    let t := centerRecipeTriple diagonalSeedTriples code
    DiagonalCycleAction (centerRecipeWord diagonalSeeds code) (cycle t.1 t.2.1 t.2.2) := by
  let base := centerRecipeSeed code
  let axes := (centerRecipeFrame code).1
  let setup := centerRecipeSetup code
  let p := centerWordPermutation setup
  let r := frameCenterWord axes
  let t := diagonalSeedTriples[base]
  let w := centerSeedWord diagonalSeeds base
  have hbase := (checkDiagonal_iff t w).mp (diagonalSeeds_check base) |>.2
  have ⟨hab, hac, hbc⟩ := diagonalSeedTriple_distinct base
  have hrot := diagonalCycleAction_rotate w _ axes hbase
  rw [cycle_conjugate] at hrot
  have h (a b c : Fin 24) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (u : List (Move 2)) (hu : DiagonalCycleAction u (cycle (r a) (r b) (r c))) :
      let t' := canonicalTriple ((p * r) a) ((p * r) b) ((p * r) c)
      DiagonalCycleAction (mergeSliceTurns (undo inverse setup ++ u ++ setup)) (cycle t'.1 t'.2.1 t'.2.2) := by
    have hv := diagonalCycleAction_setup setup u _ (centerRecipeSetup_outer code) hu
    rw [cycle_conjugate] at hv
    dsimp only
    rw [canonicalTriple_cycle _ _ _ ((p * r).injective.ne hab) ((p * r).injective.ne hac)
      ((p * r).injective.ne hbc)]
    exact diagonalCycleAction_merge _ _ hv
  unfold centerRecipeTriple centerRecipeWord centerRecipeBody
  simp only [Function.comp_apply, centerSetupLabel_spec]
  split
  · have hrev := diagonalCycleAction_undo _ _ hrot
    rw [cycle_inverse] at hrev
    exact h _ _ _ hac hab hbc.symm _ hrev
  · exact h _ _ _ hab hac hbc _ hrot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem diagonalRecipeCheck_row (a : Fin 24) :
    (centerTriplesAt a).all (centerRecipeCheck diagonalSeeds diagonalSeedTriples diagonalRecipeRows 12) =
      true := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem diagonalCycleWords_check :
    usableCenterTriples.all (fun t => checkDiagonal t (diagonalCycleWord t)) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  let code := centerRecipeCode diagonalRecipeRows t.1 t.2.1 t.2.2
  have ht' : t ∈ (List.finRange 24).flatMap centerTriplesAt := ht
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp ht'
  have h : (code ≠ 0 ∧ centerRecipeTriple diagonalSeedTriples code = t) ∧
      (centerRecipeWord diagonalSeeds code).length ≤ 12 := by
    simpa only [centerRecipeCheck, Bool.and_eq_true_iff, bne_iff_ne, decide_eq_true_eq] using
      List.all_eq_true.mp (diagonalRecipeCheck_row a) t ha
  change checkDiagonal t (if code = 0 then [] else centerRecipeWord diagonalSeeds code) = true
  rw [ite_eq_right h.1.1, checkDiagonal_iff]
  have ha := diagonalRecipeWord_action code
  exact ⟨h.2, h.1.2 ▸ ha⟩

theorem diagonalCycleWord_correct (t : CenterTriple) (ht : usableTriple t = true) :
    checkDiagonal t (diagonalCycleWord t) = true := by
  have hmem : t ∈ usableCenterTriples := by
    rcases t with ⟨a, b, c⟩
    simp only [usableCenterTriples, List.bind_eq_flatMap, List.mem_flatMap]
    exact ⟨a, List.mem_finRange a, b, List.mem_finRange b, c, List.mem_finRange c, by simp [ht]⟩
  exact List.all_eq_true.mp diagonalCycleWords_check t hmem

end Rubik.Cube
