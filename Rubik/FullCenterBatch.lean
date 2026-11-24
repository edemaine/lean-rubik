module

public import Rubik.DiagonalCycles
import Mathlib.Tactic

/-! A rectangle certificate covering both the ordinary and diagonal
center orbits of an even cube. -/

@[expose] public section

namespace Rubik.Cube

open Network

def fullCenterGrid (m : ℕ) : Grid (Move m) (State m) (Fin 24 → Color) (Fin m) (Fin m) where
  execute := execute
  execute_nil := (centerGrid m faceIndex).execute_nil
  execute_append := (centerGrid m faceIndex).execute_append
  cell q i j := faceIndex ∘ orbitColor i.succ j.succ q

def checkFullBatch (word : List (Move 2)) (p : Equiv.Perm (Fin 24)) : Bool :=
  let small := batchWord (m := 1) [1] [1] word
  checkBatch word p && checkQuiet word &&
    ((List.finRange 24).all (fun k =>
      (eval permutation small (diagonalWire k)).val == (diagonalWire (p k)).val) &&
    (((moved small).filter fun s => onDiagonal s = false).card == 0))

private theorem fullBatch_move {m : ℕ} (word : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (hc : checkFullBatch word p = true) (rows cols : Finset (Fin m)) (i j : Fin m) (k : Fin 24) :
    eval permutation (batchWord (depthList rows) (depthList cols) word) (speffz i.succ j.succ k) =
      speffz i.succ j.succ (if i ∈ rows ∧ j ∈ cols then p k else k) := by
  simp only [checkFullBatch, Bool.and_eq_true_iff, beq_iff_eq] at hc
  by_cases h : i = j
  · subst j
    have hd := Fin.succ_ne_zero i
    rw [← liftOne_diagonalWire, ← liftOne_projectWord hd]
    by_cases ht : i ∈ rows ∧ i ∈ cols
    · rw [ite_eq_left ht, eval_projectBatch hd _ _ (depthList_nodup _) (depthList_nodup _)
        (depthList_nonzero _) (depthList_nonzero _)]
      simp only [activeDepth, (mem_depthList _ _).mpr ht.1, (mem_depthList _ _).mpr ht.2, ite_true]
      rw [← liftOne_diagonalWire i.succ (p k)]
      exact congrArg (liftOne i.succ) (Subtype.ext
        (beq_iff_eq.mp (List.all_eq_true.mp hc.2.1 k (List.mem_finRange k))))
    · rw [ite_eq_right ht, eval_projectBatch_quiet hd _ _ (depthList_nodup _) (depthList_nodup _)
        (depthList_nonzero _) (depthList_nonzero _) word hc.1.2 (by simpa only [mem_depthList] using ht)]
      exact liftOne_diagonalWire i.succ k
  · simpa only [mem_depthList] using
      checkBatch_correct word p hc.1.1 (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
        (fun he => h (Fin.succ_injective _ he)) (depthList rows) (depthList cols)
        (depthList_nodup _) (depthList_nodup _) (depthList_nonzero _) (depthList_nonzero _) k

theorem fullBatch_fixed {m : ℕ} (word : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (hc : checkFullBatch word p = true) (rows cols : Finset (Fin m)) (i : Fin m)
    (s : Sticker m) (hs : OneDepth i.succ s) (hdiag : ∀ k : Fin 24, speffz i.succ i.succ k ≠ s) :
    eval permutation (batchWord (depthList rows) (depthList cols) word) s = s := by
  obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hs
  have hd := Fin.succ_ne_zero i
  simp only [checkFullBatch, Bool.and_eq_true_iff, beq_iff_eq] at hc
  rw [← liftOne_projectWord hd]
  by_cases ht : i ∈ rows ∧ i ∈ cols
  · rw [eval_projectBatch hd _ _ (depthList_nodup _) (depthList_nodup _)
      (depthList_nonzero _) (depthList_nonzero _)]
    simp only [activeDepth, (mem_depthList _ _).mpr ht.1, (mem_depthList _ _).mpr ht.2, ite_true]
    apply congrArg (liftOne i.succ)
    apply fixes_of_moved_filter_empty _ _ hc.2.2
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hh
    have he : ref = diagonalWire k := Subtype.ext (beq_iff_eq.mp hk)
    exact hdiag k (by rw [← liftOne_diagonalWire, he])
  · rw [eval_projectBatch_quiet hd _ _ (depthList_nodup _) (depthList_nodup _)
      (depthList_nonzero _) (depthList_nonzero _) word hc.1.2 (by simpa only [mem_depthList] using ht)]
    rfl

def fullStage (m : ℕ) (word : List (Move 2)) (p : Equiv.Perm (Fin 24))
    (hc : checkFullBatch word p = true) : RectangleStage (fullCenterGrid m) where
  action := permute p
  word rows cols := batchWord (depthList rows) (depthList cols) word
  fixed := word.countP (fun t => t.2.1.1 == 0)
  rowCost := word.countP (fun t => t.2.1.1 == 1)
  columnCost := word.countP (fun t => t.2.1.1 == 2)
  length_le rows cols := by rw [batchWord_length]; simp [depthList]
  effect rows cols q i j := by
    let moves := batchWord (depthList rows) (depthList cols) word
    let perm := eval permutation moves
    let slot := speffz i.succ j.succ
    have hact := fullBatch_move word p hc rows cols i j
    by_cases ht : i ∈ rows ∧ j ∈ cols
    · simp only [ht, true_and, ite_true] at hact ⊢
      funext k
      have hk : perm.symm (slot k) = slot (p.symm k) := by
        apply perm.symm_apply_eq.mpr
        rw [hact, p.apply_symm_apply]
      exact congrArg (faceIndex ∘ q) hk
    · simp only [ht, ite_false] at hact ⊢
      funext k
      have hk : perm.symm (slot k) = slot k := perm.symm_apply_eq.mpr (hact k).symm
      exact congrArg (faceIndex ∘ q) hk

end Rubik.Cube
