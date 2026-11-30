module

public import Rubik.Slotnet61GridSelection
import Mathlib.Tactic

/-! Enumerate the even grid and the padded odd grid by scanning increasing
depth indices. The active depths are always an initial segment. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset Slotnet59

def activeDepths (m d : ℕ) : Finset (Fin m) :=
  univ.filter fun j => j.val < d

theorem activeDepths_even (m : ℕ) : activeDepths m m = univ := by
  ext j
  simp [activeDepths]

theorem activeDepths_padded (m : ℕ) : activeDepths (m + 1) m = univ.erase (Fin.last m) := by
  ext j
  simp only [activeDepths, mem_filter, mem_univ, true_and, mem_erase, and_true]
  constructor
  · intro h he
    subst j
    exact (Nat.lt_irrefl m) h
  · intro h
    have hn := j.isLt
    by_contra! he
    exact h (Fin.ext (show j.val = m by omega))

def enumerateDepths (m : ℕ) (keep : Fin m → Bool) : List (Fin (m + 1)) :=
  ((List.finRange m).filter keep).map Fin.succ

theorem enumerateDepths_eq {m : ℕ} (D : Finset (Fin m)) (keep : Fin m → Bool)
    (hkeep : ∀ i, keep i = true ↔ i ∈ D) :
    enumerateDepths m keep = depthList D := by
  have hperm : ((List.finRange m).filter keep).Perm D.sort := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (D.sort_nodup _)).mpr
    intro i
    simp [hkeep]
  exact congrArg (List.map Fin.succ) (hperm.eq_of_pairwise' ((List.pairwise_le_finRange m).filter _)
    (Finset.pairwise_sort ..))

def enumerateStrips (m d W : ℕ) : List (List (Fin (m + 1)) × List (Fin (m + 1))) :=
  (List.range (m / W + 1)).map fun k =>
    (enumerateDepths m (fun j => decide (j.val < d ∧ j.val / W = k)),
      enumerateDepths m (fun j => decide (j.val < d ∧ j.val / W ≠ k)))

theorem enumerateStrips_eq (m d W : ℕ) :
    enumerateStrips m d W = partitionStrips (activeDepths m d) W := by
  unfold enumerateStrips partitionStrips
  apply List.map_congr_left
  intro k _
  congr 1
  · apply enumerateDepths_eq
    intro j
    simp [activeDepths, stripRowsWithin, RectangleStage.stripRows, and_comm]
  · apply enumerateDepths_eq
    intro j
    simp [activeDepths, stripRowsWithin, RectangleStage.stripRows]

/-- Scan every depth twice per strip to enumerate its rows and columns. -/
theorem enumerateStrips_visits_le {m W : ℕ} (hm : 0 < m) :
    2 * (m / W + 1) * m ≤ 4 * m ^ 2 := by
  have hdiv := Nat.div_le_self m W
  have hcount : m / W + 1 ≤ 2 * m := by omega
  calc
    _ ≤ 2 * (2 * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcount)
    _ = _ := by ring

end Rubik.Cube.Slotnet61
