module

public import Rubik.FlatFourChoiceStageSound
import all Rubik.FlatFourChoiceDeterministic
import Mathlib.Tactic

/-! Relate the consecutive row enumeration of the RAM to the strips
used by the deterministic preparation proof. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.PrepRAM

open StageRAM Deterministic Finset RectangleStage

def rows (m w t : ℕ) : List (Fin m) :=
  (List.finRange (height m w t)).map rowOf

@[simp] theorem rows_length (m w t : ℕ) : (rows m w t).length = height m w t := by
  simp [rows]

theorem rowOf_get {m w t : ℕ} (i : Fin (rows m w t).length) :
    ((rows m w t).get i).val = firstRow m w t + i.val := by
  rw [List.get_eq_getElem]
  change ((List.finRange (height m w t)).map rowOf)[i.val].val = _
  simp [rowOf]

theorem rows_eq_stripList {m w t : ℕ} (hw : 0 < w) : rows m w t = stripList m w t := by
  have hinj : Function.Injective (rowOf (m := m) (w := w) (t := t)) :=
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · unfold rows
    apply List.pairwise_map.mpr ((List.pairwise_le_finRange _).imp _)
    intro a b hab
    exact Nat.add_le_add_left hab _
  · exact (List.pairwise_le_finRange _).filter _
  · apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hinj) (stripList_nodup m w t)).mpr
    intro i
    rw [mem_stripList, List.mem_map]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact row_mem hw j
    · intro hi
      let r := rowOrder (t := t) hw |>.symm ⟨i, hi⟩
      have hr : rowOf r = i := congrArg Subtype.val ((rowOrder (t := t) hw).apply_symm_apply ⟨i, hi⟩)
      exact ⟨r, List.mem_finRange _, hr⟩

theorem row_pick {m u t : ℕ} (hu : 0 < u) (q : Board (Fin m) (Fin m))
    (k : Fin (rows m (wide u) t).length) :
    let i := (rows m (wide u) t).get k
    preparation q u i =
      ((RowSelection.select q u (rows m (wide u) t)).1[k.val]?).getD 0 := by
  let i := (rows m (wide u) t).get k
  have hw : 0 < wide u := by unfold wide; omega
  have hrs := rows_eq_stripList hw (m := m) (t := t)
  have hi : i ∈ stripRows m (wide u) t := by
    apply mem_stripList.mp
    rw [← hrs]
    exact List.get_mem _ _
  have ht := (mem_filter.mp hi).2
  have hget : (stripList m (wide u) t).idxOf i = k.val := by
    rw [← hrs]
    exact ((show (rows m (wide u) t).Nodup by rw [hrs]; exact stripList_nodup ..)).idxOf_getElem k.val k.isLt
  change preparation q u i = _
  unfold preparation
  dsimp only
  rw [ht, hget, stripSelection, ← hrs]

theorem row_exists {m w : ℕ} (hw : 0 < w) (i : Fin m) :
    ∃ (t : Fin (Sparse.oddStripCount m w)) (j : Fin (rows m w t.val).length),
      (rows m w t.val).get j = i := by
  let t : Fin (Sparse.oddStripCount m w) := ⟨i.val / w,
    (Nat.div_le_div_right i.isLt.le).trans_lt (Sparse.oddStripCount_bounds ..).1⟩
  have hi : i ∈ stripRows m w t.val := by simp [stripRows, t]
  obtain ⟨j, hj⟩ := (rowOrder hw).surjective ⟨i, hi⟩
  let k : Fin (rows m w t.val).length := ⟨j.val, by rw [rows_length]; exact j.isLt⟩
  refine ⟨t, k, Fin.ext ?_⟩
  rw [rowOf_get]
  exact congrArg (fun p : stripRows m w t.val => p.val.val) hj

end Rubik.Flat.FourChoice.PrepRAM
