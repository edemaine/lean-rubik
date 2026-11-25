module

public import Rubik.OddHTMJobCover
import Mathlib.Tactic

/-! The edge pattern of a reoriented word. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem reorientEdgePattern_word (s : PositionPerm) (hs : s ∈ symmetries) (w v : List Turn)
    (he : eval action v = s⁻¹ * eval action w * s) :
    reorientEdgePattern s hs (wordEdgePattern w) = wordEdgePattern v := by
  rw [wordEdgePattern, reorientEdgePattern_comp]
  let a := (symmetryEdgeAction s⁻¹ (symmetries_inv hs)).comp
    ((edgeOccupants w).comp (symmetryEdgeAction s hs))
  change a.pattern = (edgeOccupants v).pattern
  funext i
  have h : a.onSticker (i, 0) = (edgeOccupants v).onSticker (i, 0) := by
    apply Function.LeftInverse.injective edgeCode_sticker
    rw [show edgeSticker (a.onSticker (i, 0)) =
      (s⁻¹ * eval action w * s).symm (edgeSticker (i, 0)) from conjugatedEdges_apply s hs w (i, 0),
      edgeOccupants_apply, he]
  have hp : a.piece i = (edgeOccupants v).piece i := congrArg Prod.fst h
  have hf : a.flip i = (edgeOccupants v).flip i := by
    simpa [EdgeAction.onSticker] using congrArg Prod.snd h
  simp only [EdgeAction.pattern, hp, hf]

end Rubik.Cube.Odd.HTM
