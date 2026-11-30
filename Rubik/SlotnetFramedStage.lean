module

public import Rubik.SlotnetColumnFrame
public import Rubik.OneTurnStageProjection
import Mathlib.Tactic

/-! Adjust a stage for the plain turns received before its active sub-strip. -/

@[expose] public section

namespace Rubik.Cube.SlotnetColumnFrame

open SlotnetRowRandomization OneTurnStage.Projection

def adjustment (t : OneTurnStage) (n : ℕ) : List (Move 2) :=
  framePower t.column.2.1.2 t.column.2.2 n

/-- Prepend the inverse frame to both row settings. The listed cycles of
the original stage are used only through its checked reference action. -/
def framedStage (t : OneTurnStage) (n : ℕ) : OneTurnStage :=
  {t with baseline := undo inverse (adjustment t n) ++ t.baseline}

theorem framedStage_baseline_length (t : OneTurnStage) (n : ℕ) :
    (framedStage t n).baseline.length ≤ t.baseline.length + 138 := by
  have hword (side : Bool) (angle : Angle) : (frameWord side angle).length ≤ 46 := by
    cases side <;> cases angle <;> decide +kernel
  have hmod : n % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  simp only [framedStage, List.length_append, undo_length, adjustment, framePower,
    List.length_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have h := Nat.mul_le_mul hmod (hword t.column.2.1.2 t.column.2.2)
  omega

private theorem adjustment_rows (t : OneTurnStage) (n : ℕ) :
    ∀ a ∈ adjustment t n, a.2.1.1 ≠ 2 := by
  intro a ha
  obtain ⟨w, hw, ha⟩ := List.mem_flatten.mp ha
  have hw' : w = frameWord t.column.2.1.2 t.column.2.2 := by
    have hm := List.mem_replicate.mp hw
    exact hm.2
  subst w
  exact frameWord_rows_only _ _ a ha

theorem framedStage_shape (t : OneTurnStage) (n : ℕ) (h : ReferenceShape t) :
    ReferenceShape (framedStage t n) := by
  refine ⟨h.columnDepth, ?_, h.switchRows⟩
  intro u hu
  rcases List.mem_append.mp hu with hp | hp
  · simp only [undo, List.mem_reverse, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    have hrow := adjustment_rows t n v hv
    rcases v with ⟨axis, coord, angle⟩
    cases angle <;> exact hrow
  · exact h.baselineRows _ hp

private theorem action_append (u v : List (Move 2)) :
    rowAction (u ++ v) = rowAction v * rowAction u := by
  simp only [rowAction, batchWord, List.flatMap_append, eval_append]

private theorem action_undo (u : List (Move 2)) :
    rowAction (undo inverse u) = (rowAction u)⁻¹ :=
  eval_batchWord_undo [1] [] (by simp) (by simp) u

private theorem outerAction_append (u v : List (Move 2)) :
    outerAction (u ++ v) = outerAction v * outerAction u := by
  simp only [outerAction, batchWord, List.flatMap_append, eval_append]

private theorem adjustment_idle (t : OneTurnStage) (n : ℕ) :
    outerAction (adjustment t n) = 1 := by
  unfold adjustment framePower
  generalize n % 4 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, outerAction_append, ih,
      frameWord_outer_idle, mul_one]

/-- Inactive sub-strips still see idle row setup and switching. -/
theorem framedStage_idle (t : OneTurnStage) (n : ℕ)
    (h : outerAction t.baseline = 1 ∧ outerAction t.switch = 1) :
    outerAction (framedStage t n).baseline = 1 ∧ outerAction (framedStage t n).switch = 1 := by
  refine ⟨?_, h.2⟩
  change outerAction (undo inverse (adjustment t n) ++ t.baseline) = 1
  have hu : outerAction (undo inverse (adjustment t n)) = (outerAction (adjustment t n))⁻¹ :=
    eval_batchWord_undo [] [] (by simp) (by simp) _
  rw [outerAction_append, hu, adjustment_idle, h.1, inv_one, mul_one]

/-- The new reference action is the conjugate of the original option
by the reference row frame. -/
theorem framedStage_action (t : OneTurnStage) (n : ℕ) (b : Bool) (h : ReferenceShape t) :
    eval permutation (batchWord [1] [2] ((framedStage t n).word b)) =
      rowAction (adjustment t n) * eval permutation (batchWord [1] [2] (t.word b)) *
        (rowAction (adjustment t n))⁻¹ := by
  have hrow : (framedStage t n).rowState b =
      undo inverse (adjustment t n) ++ t.rowState b := by
    cases b <;> simp [framedStage, OneTurnStage.rowState, List.append_assoc]
  rw [reference_word_of_shape _ (framedStage_shape t n h) b, reference_word_of_shape t h b, hrow]
  change (rowAction (undo inverse (adjustment t n) ++ t.rowState b))⁻¹ *
      permutation t.column * rowAction (undo inverse (adjustment t n) ++ t.rowState b) = _
  rw [action_append, action_undo]
  simp only [rowAction]
  group

private theorem adjustment_selected (t : OneTurnStage) (n : ℕ)
    (hc : t.column = column t.column.2.1.2 t.column.2.2) (i : Fin 24) :
    rowAction (adjustment t n) (speffz 2 1 i) = (permutation t.column ^ n) (speffz 2 1 i) := by
  have h := framePower_selected t.column.2.1.2 t.column.2.2 n i
  rw [← hc] at h
  exact h

/-- On the selected orbit, the frame is the required power of the plain turn. -/
theorem framedStage_selected (t : OneTurnStage) (n : ℕ) (b : Bool) (h : ReferenceShape t)
    (hc : t.column = column t.column.2.1.2 t.column.2.2) (i : Fin 24) :
    eval permutation (batchWord [1] [2] ((framedStage t n).word b)) (speffz 2 1 i) =
      (permutation t.column ^ n * eval permutation (batchWord [1] [2] (t.word b)) *
        (permutation t.column ^ n)⁻¹ : Equiv.Perm (Sticker 2)) (speffz 2 1 i) := by
  let R := rowAction (adjustment t n)
  let V := permutation t.column
  let A := eval permutation (batchWord (m := 2) [1] [2] (t.word b))
  obtain ⟨j, hj⟩ := word_preserves_orbit 2 1
    (undo inverse (batchWord [1] [] (adjustment t n))) i
  rw [eval_undo _ _ inverse_perm] at hj
  change R.symm (speffz 2 1 i) = speffz 2 1 j at hj
  have hj' : (V ^ n).symm (speffz 2 1 i) = speffz 2 1 j := by
    apply (V ^ n).injective
    rw [Equiv.apply_symm_apply, ← adjustment_selected t n hc j, ← hj, Equiv.apply_symm_apply]
  obtain ⟨k, hk⟩ := word_preserves_orbit 2 1 (batchWord [1] [2] (t.word b)) j
  change A (speffz 2 1 j) = speffz 2 1 k at hk
  rw [framedStage_action t n b h]
  change R (A (R.symm (speffz 2 1 i))) = (V ^ n) (A ((V ^ n).symm (speffz 2 1 i)))
  rw [hj, hj', hk]
  exact adjustment_selected t n hc k

private theorem outside_iff (s : Sticker 2) :
    OneTurnStage.inSelectedOrbit s = false ↔ ∀ i : Fin 24, s ≠ speffz 2 1 i := by
  constructor
  · intro hs i he
    have ht : OneTurnStage.inSelectedOrbit s = true :=
      List.any_eq_true.mpr ⟨i, List.mem_finRange _, beq_iff_eq.mpr (congrArg Subtype.val he)⟩
    rw [hs] at ht
    contradiction
  · intro h
    cases hs : OneTurnStage.inSelectedOrbit s
    · rfl
    · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hs
      exact (h i (Subtype.ext (beq_iff_eq.mp hi))).elim

private theorem outside_stable (word : List (Move 2)) (s : Sticker 2)
    (hs : OneTurnStage.inSelectedOrbit s = false) :
    OneTurnStage.inSelectedOrbit (eval permutation word s) = false := by
  apply (outside_iff _).mpr
  intro i hi
  obtain ⟨j, hj⟩ := word_preserves_orbit 2 1 (undo inverse word) i
  rw [eval_undo _ _ inverse_perm, ← hi] at hj
  change (eval permutation word).symm (eval permutation word s) = _ at hj
  rw [Equiv.symm_apply_apply] at hj
  exact (outside_iff s).mp hs j hj

private theorem outside_power_inverse (turn : Move 2) (n : ℕ) (s : Sticker 2)
    (hs : OneTurnStage.inSelectedOrbit s = false) :
    OneTurnStage.inSelectedOrbit ((permutation turn ^ n).symm s) = false := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    have hp := outside_stable [inverse turn] ((permutation turn ^ n).symm s) ih
    change OneTurnStage.inSelectedOrbit (((permutation turn) ^ (n + 1))⁻¹ s) = false
    rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
    rw [eval_singleton, inverse_perm] at hp
    exact hp

private theorem checked_outside (t : OneTurnStage) (b : Bool) (h : t.checkReference = true) :
    t.checkOutside b = true := by
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  cases b
  · exact h.1.2
  · exact h.2

/-- The adjusted stage leaves the plain-turn action on all other stickers. -/
theorem framedStage_outside (t : OneTurnStage) (n : ℕ) (b : Bool)
    (h : t.checkReference = true)
    (hc : t.column = column t.column.2.1.2 t.column.2.2)
    (s : Sticker 2) (hs : OneTurnStage.inSelectedOrbit s = false) :
    eval permutation (batchWord [1] [2] ((framedStage t n).word b)) s = permutation t.column s := by
  let R := rowAction (adjustment t n)
  have hr : OneTurnStage.inSelectedOrbit (R.symm s) = false := by
    have hu := outside_stable (undo inverse (batchWord [1] [] (adjustment t n))) s hs
    rw [eval_undo _ _ inverse_perm] at hu
    exact hu
  rw [framedStage_action t n b (checked_depths t h)]
  change R ((eval permutation (batchWord [1] [2] (t.word b))) (R.symm s)) = permutation t.column s
  rw [t.outside_action b (checked_outside t b h) _ hr]
  have hcomm := framePower_commutes t.column.2.1.2 t.column.2.2 n
  rw [← hc] at hcomm
  have hpoint := congrArg (fun p : Equiv.Perm (Sticker 2) => p (R.symm s)) hcomm.eq
  change R (permutation t.column (R.symm s)) = permutation t.column (R (R.symm s)) at hpoint
  rw [hpoint, Equiv.apply_symm_apply]

/-- Framing conjugates the full reference permutation by a power of
the plain column action. This also accounts for the exceptional stickers. -/
theorem framedStage_reference (t : OneTurnStage) (n : ℕ) (b : Bool)
    (h : t.checkReference = true)
    (hc : t.column = column t.column.2.1.2 t.column.2.2) :
    eval permutation (batchWord [1] [2] ((framedStage t n).word b)) =
      permutation t.column ^ n * eval permutation (batchWord [1] [2] (t.word b)) *
        (permutation t.column ^ n)⁻¹ := by
  apply Equiv.ext
  intro s
  by_cases hout : OneTurnStage.inSelectedOrbit s = false
  · rw [framedStage_outside t n b h hc s hout]
    let P := permutation t.column ^ n
    change permutation t.column s =
      P (eval permutation (batchWord (m := 2) [1] [2] (t.word b)) (P.symm s))
    rw [t.outside_action b (checked_outside t b h) _ (outside_power_inverse t.column n s hout)]
    have comm : Commute P (permutation t.column) := (Commute.refl _).pow_left _
    have he := congrArg (fun p : Equiv.Perm (Sticker 2) => p (P.symm s)) comm.eq
    change P (permutation t.column (P.symm s)) = permutation t.column (P (P.symm s)) at he
    rw [he, Equiv.apply_symm_apply]
  · have hin := Bool.eq_true_of_not_eq_false hout
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hin
    have he := Subtype.ext (beq_iff_eq.mp hi)
    subst s
    exact framedStage_selected t n b (checked_depths t h) hc i

end Rubik.Cube.SlotnetColumnFrame
