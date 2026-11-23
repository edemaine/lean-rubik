module

public import Rubik.BatchCertificate
public import Rubik.Grid
import Mathlib.Tactic

/-! A certificate for a reference stage yields a rectangle stage on all
off-diagonal center orbits of every even cube. -/

@[expose] public section

namespace Rubik.Cube

/-- Diagonal orbits have their own case in the geometry. They are omitted
from the grid projection used for the strip argument. -/
def centerGrid {C : Type*} (m : ℕ) (label : Face → C) :
    Grid (Move m) (State m) (Option (Fin 24 → C)) (Fin m) (Fin m) where
  execute := execute
  execute_nil _ := rfl
  execute_append u v q := by
    unfold execute
    rw [eval_append]
    rfl
  cell q i j := if i = j then none else some (label ∘ orbitColor i.succ j.succ q)

noncomputable def depthList {m : ℕ} (s : Finset (Fin m)) : List (Fin (m + 1)) :=
  s.toList.map Fin.succ

private theorem depthList_nodup {m : ℕ} (s : Finset (Fin m)) :
    (depthList s).Nodup :=
  s.nodup_toList.map (Fin.succ_injective m)

private theorem depthList_nonzero {m : ℕ} (s : Finset (Fin m)) :
    0 ∉ depthList s := by simp [depthList, Fin.succ_ne_zero]

private theorem mem_depthList {m : ℕ} (s : Finset (Fin m)) (i : Fin m) :
    i.succ ∈ depthList s ↔ i ∈ s := by simp [depthList]

/-- Lift one checked reference template to a rectangle move on all
off-diagonal orbits at arbitrary cube size. -/
noncomputable def certifiedRectangleStage {C : Type*} (m : ℕ) (label : Face → C)
    (word : List (Move 2)) (p : Equiv.Perm (Fin 24)) (hc : checkBatch word p = true) :
    RectangleStage (centerGrid m label) where
  action := Option.map (permute p)
  word rows cols := batchWord (depthList rows) (depthList cols) word
  fixed := word.countP (fun t => t.2.1.1 == 0)
  rowCost := word.countP (fun t => t.2.1.1 == 1)
  columnCost := word.countP (fun t => t.2.1.1 == 2)
  length_le rows cols := by
    rw [batchWord_length]
    simp [depthList]
  effect rows cols q i j := by
    by_cases hij : i = j
    · simp [centerGrid, hij]
    · let moves := batchWord (depthList rows) (depthList cols) word
      let perm := eval permutation moves
      let slot := speffz i.succ j.succ
      have hact (k : Fin 24) :
          perm (slot k) = slot (if i ∈ rows ∧ j ∈ cols then p k else k) := by
        simpa only [mem_depthList] using
          checkBatch_correct word p hc (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
            (fun h => hij (Fin.succ_injective m h)) (depthList rows) (depthList cols)
            (depthList_nodup _) (depthList_nodup _) (depthList_nonzero _) (depthList_nonzero _) k
      simp only [centerGrid, hij, ite_false]
      by_cases ht : i ∈ rows ∧ j ∈ cols
      · simp only [ht, Option.map_some]
        congr 1
        funext k
        have hk : perm.symm (slot k) = slot (p.symm k) := by
          apply perm.symm_apply_eq.mpr
          rw [hact, ite_eq_left ht, p.apply_symm_apply]
        exact congrArg (label ∘ q) hk
      · simp only [ht, ite_false, Option.some.injEq]
        funext k
        have hk : perm.symm (slot k) = slot k := by
          apply perm.symm_apply_eq.mpr
          rw [hact, ite_eq_right ht]
        exact congrArg (label ∘ q) hk

end Rubik.Cube
