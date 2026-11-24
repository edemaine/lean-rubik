module

public import Rubik.Batch
import Mathlib.Tactic

/-! Reversing a reference word reverses the action of its batched word. -/

@[expose] public section

namespace Rubik.Cube

private theorem eval_layerWord_reverse {m : Nat} (a : Axis) (s : Bool) (q : Angle)
    (ds : List (Fin (m + 1))) (hn : ds.Nodup) :
    eval permutation (layerWord a s q ds.reverse) = eval permutation (layerWord a s q ds) := by
  apply Equiv.ext
  intro x
  rw [eval_layerWord _ _ _ _ (List.nodup_reverse.mpr hn), eval_layerWord _ _ _ _ hn]
  simp only [List.mem_reverse]

private theorem eval_expandReferenceTurn_inverse {m : Nat} (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hc : cols.Nodup) (u : Move 2) :
    eval permutation (expandReferenceTurn rows cols (inverse u)) =
      (eval permutation (expandReferenceTurn rows cols u))⁻¹ := by
  rcases u with ⟨a, ⟨d, s⟩, q⟩
  let ds := depthsFor rows cols d
  have hn : ds.Nodup := by
    fin_cases d <;> simp [ds, depthsFor, hr, hc]
  let q' := (inverse (a, ((0 : Fin 3), s), q)).2.2
  have hinv : ∀ (d' : Fin (m + 1)), inverse (a, (d', s), q) = (a, (d', s), q') := by
    intro d'
    cases q <;> rfl
  have hu : inverse (a, (d, s), q) = (a, (d, s), q') := by cases q <;> rfl
  rw [hu, ← eval_undo _ inverse inverse_perm]
  change eval permutation (layerWord a s q' ds) =
    eval permutation (undo inverse (layerWord a s q ds))
  rw [← eval_layerWord_reverse a s q' ds hn]
  congr 1
  simp [undo, layerWord, ← List.map_reverse, List.map_map, Function.comp_def, hinv]

/-- For batches using distinct depths in each list, the inverse reference word
induces the inverse action. -/
theorem eval_batchWord_undo {m : Nat} (rows cols : List (Fin (m + 1)))
    (hr : rows.Nodup) (hc : cols.Nodup) (word : List (Move 2)) :
    eval permutation (batchWord rows cols (undo inverse word)) =
      (eval permutation (batchWord rows cols word))⁻¹ := by
  induction word with
  | nil => simp [undo, batchWord]
  | cons u word ih =>
    have h : undo inverse (u :: word) = undo inverse word ++ [inverse u] := by simp [undo]
    rw [h]
    simp only [batchWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, eval_append, mul_inv_rev] at ih ⊢
    rw [ih, eval_expandReferenceTurn_inverse _ _ hr hc]

end Rubik.Cube
