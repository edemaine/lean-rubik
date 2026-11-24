module

public import Rubik.OddHTMJobKey
public meta import Rubik.OddHTMJobKey
public import Rubik.OddHTMCoverView
public meta import Rubik.OddHTMCoverView
import Mathlib.Tactic

/-! Compute the change of the corner-twist field under the axial symmetries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 8192 in
private theorem cornerCode_check :
    (cornerStickers.all fun e => cornerCode (cornerSticker e) == e) = true := by
  decide +native

theorem cornerCode_sticker (e : CornerSticker) : cornerCode (cornerSticker e) = e :=
  beq_iff_eq.mp (List.all_eq_true.mp cornerCode_check e (mem_cornerStickers e))

def axialCornerScale (s : PositionPerm) : CornerTwist :=
  (cornerCode (s (cornerSticker (0, 1)))).2

def axialCornerMap (s : PositionPerm) (e : CornerSticker) : CornerSticker :=
  ((cornerImage s e.1).1, axialCornerScale s * e.2)

def checkAxialCorners (s : PositionPerm) : Bool :=
  (axialCornerScale s⁻¹ * axialCornerScale s == 1) &&
  cornerStickers.all fun e =>
    (cornerSticker (axialCornerMap s e)).val == (s (cornerSticker e)).val &&
    (cornerSticker (axialCornerMap s⁻¹ e)).val == (s⁻¹ (cornerSticker e)).val

set_option maxRecDepth 8192 in
private theorem axialCorners_check : axialSymmetries.all checkAxialCorners = true := by
  decide +native

theorem axialCorners (s : PositionPerm) (hs : s ∈ axialSymmetries) :
    axialCornerScale s⁻¹ * axialCornerScale s = 1 ∧
      (∀ e, cornerSticker (axialCornerMap s e) = s (cornerSticker e) ∧
        cornerSticker (axialCornerMap s⁻¹ e) = s⁻¹ (cornerSticker e)) := by
  have h := List.all_eq_true.mp axialCorners_check s hs
  simp only [checkAxialCorners, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun e => ⟨Subtype.ext (h.2 e (mem_cornerStickers e)).1,
    Subtype.ext (h.2 e (mem_cornerStickers e)).2⟩⟩

def axialTwists (s : PositionPerm) (b : CornerIndex → CornerTwist) : CornerIndex → CornerTwist :=
  fun i => axialCornerScale s⁻¹ * b (cornerImage s i).1

theorem axialTwists_conjugate (s : PositionPerm) (hs : s ∈ axialSymmetries) (w v : List Turn)
    (he : eval action v = s⁻¹ * eval action w * s) :
    (cornerOccupants v).twist = axialTwists s (cornerOccupants w).twist := by
  funext i
  have corners := (axialCorners s hs).2
  have h : (cornerOccupants v).onSticker (i, 0) =
      axialCornerMap s⁻¹ ((cornerOccupants w).onSticker (axialCornerMap s (i, 0))) := by
    apply Function.LeftInverse.injective cornerCode_sticker
    rw [cornerOccupants_apply, (corners _).2, cornerOccupants_apply, (corners _).1, he]
    rfl
  simpa only [CornerAction.onSticker, axialCornerMap, axialTwists, mul_zero, zero_add] using
    congrArg Prod.snd h

end Rubik.Cube.Odd.HTM
