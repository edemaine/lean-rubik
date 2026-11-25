module

public import Rubik.OddHTMSuperflipCertificate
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

end EdgeEleven
end Rubik.Cube.Odd.HTM
