module

public import Rubik.OddHTMSuperflipCertificate
public import Rubik.OddHTMCornerModel
import Mathlib.Tactic

/-! The projected edge action of superflip needs more than eleven face turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM
namespace EdgeEleven

theorem superflip_edges_not_matched (w : List Turn) (h : w.length ≤ 11)
    (he : ∀ e : EdgeSticker, eval action w (edgeSticker e) = eval action superflip (edgeSticker e)) :
    False :=
  superflip_not_matched_kernel h he

/-- Some reachable middle-edge configuration requires more than eleven face
turns even if the other cubies may end in any position. -/
theorem superflip_not_solved (w : List Turn) (hlen : w.length ≤ 11) :
    ∃ e : EdgeSticker,
      (eval action w * eval action superflip) (edgeSticker e) ≠ edgeSticker e := by
  by_contra! h
  apply superflip_edges_not_matched (undo inverseTurn w)
  · rwa [undo_length]
  · intro e
    rw [eval_undo action inverseTurn inverseTurn_action]
    apply (eval action w).injective
    change (eval action w) ((eval action w).symm (edgeSticker e)) =
      (eval action w * eval action superflip) (edgeSticker e)
    rw [Equiv.apply_symm_apply]
    exact (h e).symm

private def edgeColorPair (e : EdgeSticker) : Face × Face :=
  (solved (edgeSticker e), solved (edgeSticker (e.1, e.2 + 1)))

set_option maxRecDepth 8192 in
private theorem edgeColorPair_injective : Function.Injective edgeColorPair := by
  have checked : (edgeStickers.all fun e => edgeStickers.all fun f =>
      (edgeColorPair e != edgeColorPair f) || (e == f)) = true := by
    decide +kernel
  intro e f same
  have found := List.all_eq_true.mp (List.all_eq_true.mp checked e (mem_edgeStickers e))
    f (mem_edgeStickers f)
  simpa only [same, bne_self_eq_false, Bool.false_or, beq_iff_eq] using found

private theorem fixed_edges_of_fixed_colors {word : List Turn}
    (colors : ∀ e : EdgeSticker, solved (eval action word (edgeSticker e)) = solved (edgeSticker e))
    (e : EdgeSticker) : eval action word (edgeSticker e) = edgeSticker e := by
  let a := wordEdgeAction word
  have pair (i : EdgeIndex) : (a.piece i, a.flip i) = (i, 0) := by
    apply edgeColorPair_injective
    refine Prod.ext ?_ ?_
    · simpa only [edgeColorPair, a, ← wordEdgeAction_apply, EdgeAction.onSticker, zero_add] using
        colors (i, 0)
    · simpa only [edgeColorPair, a, ← wordEdgeAction_apply, EdgeAction.onSticker, zero_add, add_comm] using
        colors (i, 1)
  rw [← wordEdgeAction_apply]
  change edgeSticker (a.piece e.1, e.2 + a.flip e.1) = edgeSticker e
  have piece : a.piece e.1 = e.1 := congrArg Prod.fst (pair e.1)
  have flip : a.flip e.1 = 0 := congrArg Prod.snd (pair e.1)
  rw [piece, flip, add_zero]

/-- The visible middle-edge colors of superflip require more than eleven
face turns to solve. -/
theorem superflip_colors_not_solved (word : List Turn) (length : word.length ≤ 11) :
    ∃ e : EdgeSticker,
      solved ((eval action word * eval action superflip).symm (edgeSticker e)) ≠ solved (edgeSticker e) := by
  by_contra! colors
  let inverse := undo inverseTurn (superflip ++ word)
  have evalInverse : eval action inverse = (eval action word * eval action superflip)⁻¹ := by
    dsimp only [inverse]
    rw [eval_undo action inverseTurn inverseTurn_action, eval_append]
  have fixes (e : EdgeSticker) : eval action inverse (edgeSticker e) = edgeSticker e :=
    fixed_edges_of_fixed_colors (fun f => by rw [evalInverse]; exact colors f) e
  obtain ⟨e, displaced⟩ := superflip_not_solved word length
  apply displaced
  apply (eval action word * eval action superflip).symm.injective
  rw [Equiv.symm_apply_apply]
  have fixed := fixes e
  rw [evalInverse] at fixed
  exact fixed.symm

set_option maxRecDepth 8192 in
theorem superflip_fixes_corners (e : CornerSticker) :
    eval action superflip (cornerSticker e) = cornerSticker e := by
  have checked : (cornerStickers.all fun c =>
    (eval action superflip (cornerSticker c)).val == (cornerSticker c).val) = true := by
    decide +kernel
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp checked e (mem_cornerStickers e)))

end EdgeEleven
end Rubik.Cube.Odd.HTM
