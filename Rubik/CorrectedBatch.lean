module

public import Rubik.ExceptionalBatch
public import Rubik.Universal
import Mathlib.Tactic

/-! Repair the shared-depth effects of each batch while staying off
the other center orbits. The repair increases only the row charge. -/

@[expose] public section

namespace Rubik.Cube

def repairWord {m : ℕ} (w : List (Move 2)) (i : Fin m) : List (Move m) :=
  undo inverse (batchWord [i.succ] [i.succ] w)

theorem singletonBatch_length {m : ℕ} (w : List (Move 2)) (d e : Fin (m + 1)) :
    (batchWord [d] [e] w).length = w.length := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change (expandReferenceTurn [d] [e] t ++ batchWord [d] [e] w).length = _
    rw [List.length_append, ih]
    rcases t with ⟨axis, ⟨j, side⟩, angle⟩
    fin_cases j <;> simp [expandReferenceTurn, depthsFor, layerWord, Nat.add_comm]

@[simp] theorem repairWord_length {m : ℕ} (w : List (Move 2)) (i : Fin m) :
    (repairWord w i).length = w.length := by
  rw [repairWord, undo_length, singletonBatch_length]

noncomputable def correctedBatch {m : ℕ} (rows cols : Finset (Fin m)) (w : List (Move 2)) : List (Move m) :=
  batchWord (depthList rows) (depthList cols) w ++ (rows ∩ cols).toList.flatMap (repairWord w)

theorem eval_projectCorrectedBatch {m : ℕ} (i : Fin m) (rows cols : Finset (Fin m)) (w : List (Move 2))
    (hq : checkQuiet w = true) :
    eval (projectMove i.succ) (correctedBatch rows cols w) = 1 := by
  have hd := Fin.succ_ne_zero i
  have hoff (j : Fin m) (hji : j ≠ i) : eval (projectMove i.succ) (repairWord w j) = 1 := by
    have hne : i.succ ≠ j.succ := fun h => hji ((Fin.succ_injective m h).symm)
    rw [repairWord, eval_undo _ _ (projectMove_inverse _),
      eval_projectBatch_quiet hd _ _ (by simp) (by simp)
        (by simp [Ne.symm (Fin.succ_ne_zero j)]) (by simp [Ne.symm (Fin.succ_ne_zero j)]) w hq (by simp [hne]), inv_one]
  rw [correctedBatch, eval_append,
    eval_single_block _ _ _ _ (rows ∩ cols).nodup_toList hoff]
  by_cases h : i ∈ rows ∩ cols
  · obtain ⟨hr, hc⟩ := Finset.mem_inter.mp h
    rw [ite_eq_left (Finset.mem_toList.mpr h),
      eval_projectBatch_shared hd _ _ (depthList_nodup _) (depthList_nodup _)
        (depthList_nonzero _) (depthList_nonzero _) w
        ((mem_depthList _ _).mpr hr) ((mem_depthList _ _).mpr hc),
      repairWord, eval_undo _ _ (projectMove_inverse _), inv_mul_cancel]
  · rw [ite_eq_right (fun hm => h (Finset.mem_toList.mp hm)), one_mul]
    apply eval_projectBatch_quiet hd _ _ (depthList_nodup _) (depthList_nodup _)
      (depthList_nonzero _) (depthList_nonzero _) w hq
    simpa [mem_depthList] using h

private theorem repair_fixes_orbit {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (w : List (Move 2)) (p : Equiv.Perm (Fin 24)) (hc : checkBatch w p = true)
    (d : Fin m) (k : Fin 24) :
    eval permutation (repairWord w d) (speffz i.succ j.succ k) = speffz i.succ j.succ k := by
  have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective m h)
  have hno : ¬ (i.succ ∈ [d.succ] ∧ j.succ ∈ [d.succ]) := by
    simp only [List.mem_singleton]
    exact fun h => hne (h.1.trans h.2.symm)
  have heq := checkBatch_correct w p hc (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) hne
    [d.succ] [d.succ] (by simp) (by simp) (by simp [Ne.symm (Fin.succ_ne_zero d)]) (by simp [Ne.symm (Fin.succ_ne_zero d)]) k
  rw [ite_eq_right hno] at heq
  rw [repairWord, eval_undo _ _ inverse_perm]
  exact (Equiv.symm_apply_eq _).mpr heq.symm

private theorem repairs_fix_orbit {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (w : List (Move 2)) (p : Equiv.Perm (Fin 24)) (hc : checkBatch w p = true)
    (depths : List (Fin m)) (k : Fin 24) :
    eval permutation (depths.flatMap (repairWord w)) (speffz i.succ j.succ k) =
      speffz i.succ j.succ k := by
  induction depths with
  | nil => rfl
  | cons d depths ih =>
    rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply, repair_fixes_orbit hij w p hc, ih]

/-- A corrected rectangle gives the original center action while preserving
each exceptional projection. -/
noncomputable def correctedStage {C : Type*} (m : ℕ) (label : Face → C)
    (w : List (Move 2)) (p : Equiv.Perm (Fin 24)) (hc : checkBatch w p = true) :
    RectangleStage (centerGrid m label) where
  action := Option.map (permute p)
  word rows cols := correctedBatch rows cols w
  fixed := w.countP (fun t => t.2.1.1 == 0)
  rowCost := w.countP (fun t => t.2.1.1 == 1) + w.length
  columnCost := w.countP (fun t => t.2.1.1 == 2)
  length_le rows cols := by
    have hp (l : List (Fin m)) : (l.flatMap (repairWord w)).length = l.length * w.length := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.flatMap_cons, List.length_append, repairWord_length, ih, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
    unfold correctedBatch
    rw [List.length_append, batchWord_length, hp]
    simp only [depthList, List.length_map, Finset.length_toList]
    have hi : (rows ∩ cols).card ≤ rows.card := Finset.card_le_card Finset.inter_subset_left
    rw [Nat.add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right w.length hi) _).trans_eq (by ring)
  effect rows cols q i j := by
    have h := (certifiedRectangleStage m label w p hc).effect rows cols q i j
    simp only [certifiedRectangleStage] at h
    by_cases hij : i = j
    · simp [centerGrid, hij]
    · rw [← h]
      simp only [centerGrid, hij, ite_false, Option.some.injEq]
      funext k
      change label (q ((eval permutation (correctedBatch rows cols w)).symm
        (speffz i.succ j.succ k))) =
        label (q ((eval permutation (batchWord (depthList rows) (depthList cols) w)).symm
          (speffz i.succ j.succ k)))
      rw [correctedBatch, eval_append]
      have hp := repairs_fix_orbit hij w p hc (rows ∩ cols).toList k
      have hi : (eval permutation ((rows ∩ cols).toList.flatMap (repairWord w))).symm
          (speffz i.succ j.succ k) = speffz i.succ j.succ k :=
        (Equiv.symm_apply_eq _).mpr hp.symm
      have he (a b : Equiv.Perm (Sticker m)) (s : Sticker m) :
          (a * b).symm s = b.symm (a.symm s) := rfl
      rw [he, hi]

end Rubik.Cube
