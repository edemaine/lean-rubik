module

public import Rubik.OddHTMDiameterOrbitBeltCover
public import Rubik.OddHTMDiameterOrbitTwelveCore
public import Rubik.OddHTMKernelCubeOrder
import Mathlib.Tactic

/-! Translate each rotated four-edge projection into the original cubie coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Belts

open WordCertificate

/-- Rotate one of the three four-edge belts to the four tracked pivots. -/
def orientation (b : Fin 3) : PositionPerm :=
  symmetries[orientationIndices[b.val].val]'(by rw [symmetries_size.2]; exact orientationIndices[b.val].isLt)

theorem orientation_mem (b : Fin 3) : orientation b ∈ symmetries := List.getElem_mem _

def reorient (b : Fin 3) (p : PositionPerm) : PositionPerm :=
  orientation b * p * (orientation b)⁻¹

def Hits (p : PositionPerm) (d : ExceptionalIndex) : Prop :=
  ∀ k : Fin 4, p (stickerAt (pivot k)) = stickerAt (edge (Twelve.exceptionalImage d k))

def beltPiece (b : Fin 3) (k : Fin 4) : EdgeIndex :=
  sourcePieces[4 * b.val + k.val]'(by have := b.isLt; have := k.isLt; omega)

def beltOf (e : EdgeIndex) : Fin 3 × Fin 4 := pieceBelts[e.val]

theorem beltOf_piece (e : EdgeIndex) : beltPiece (beltOf e).1 (beltOf e).2 = e := by
  fin_cases e <;> decide +kernel

private def beltEquiv : (Fin 3 × Fin 4) ≃ EdgeIndex where
  toFun x := beltPiece x.1 x.2
  invFun := beltOf
  left_inv := by rintro ⟨b, k⟩; fin_cases b <;> fin_cases k <;> decide +kernel
  right_inv := beltOf_piece

theorem sum_belts {α : Type} [AddCommMonoid α] (f : EdgeIndex → α) :
    (∑ b : Fin 3, ∑ k : Fin 4, f (beltPiece b k)) = ∑ e : EdgeIndex, f e := by
  rw [← Finset.sum_product' Finset.univ Finset.univ, Finset.univ_product_univ]
  exact beltEquiv.sum_comp f

def projectedEdge (b : Fin 3) (d : ExceptionalIndex) (k : Fin 4) : EdgeSticker :=
  let row := absoluteImages[b.val * 124 + d.val]'(by have := b.isLt; have := d.isLt; omega)
  let image := field row 5 k.val
  (Fin.ofNat 12 (image / 2), (image : EdgeOrientation))

private def sourceOrientation (b : Fin 3) : EdgeOrientation := if b = 0 then 0 else 1

private def checkSource (b : Fin 3) : Bool :=
  (List.finRange 4).all fun k =>
    ((orientation b)⁻¹ (stickerAt (pivot k))).val ==
      (edgeSticker (beltPiece b k, sourceOrientation b)).val

private def checkTargets (b : Fin 3) (d : ExceptionalIndex) : Bool :=
  let weight := ∑ k : Fin 4, (2 : Nat) ^ (projectedEdge b d k).1.val
  let twist := ∑ k : Fin 4, (projectedEdge b d k).2
  (key b d == 2 * weight + twist.val) &&
    (List.finRange 4).all fun k =>
      let e := projectedEdge b d k
      ((orientation b)⁻¹ (stickerAt (edge (Twelve.exceptionalImage d k)))).val ==
        (edgeSticker (e.1, sourceOrientation b + e.2)).val

set_option maxRecDepth 8192 in
private theorem sourceChecked (b : Fin 3) : checkSource b = true := by
  fin_cases b <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem targetsChecked (b : Fin 3) (d : ExceptionalIndex) : checkTargets b d = true := by
  fin_cases b <;> fin_cases d <;> decide +kernel

theorem key_matches (b : Fin 3) (d : ExceptionalIndex) :
    key b d = 2 * (∑ k : Fin 4, (2 : Nat) ^ (projectedEdge b d k).1.val) +
      (∑ k : Fin 4, (projectedEdge b d k).2).val :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (targetsChecked b d)).1

/-- Under the inverse rotation, the four images give coordinates in the original cube. -/
theorem image_of_hits {p : PositionPerm} (model : CubieModel p)
    {b : Fin 3} {d : ExceptionalIndex} (h : Hits (reorient b p) d) (k : Fin 4) :
    model.edge.onSticker (beltPiece b k, 0) = projectedEdge b d k := by
  have hs := Subtype.ext (beq_iff_eq.mp
    (List.all_eq_true.mp (sourceChecked b) k (List.mem_finRange k)))
  have ht := Subtype.ext (beq_iff_eq.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (targetsChecked b d)).2 k
      (List.mem_finRange k)))
  have hp := congrArg (fun s => (orientation b)⁻¹ s) (h k)
  change (orientation b).symm
    (orientation b (p ((orientation b).symm (stickerAt (pivot k))))) = _ at hp
  rw [Equiv.symm_apply_apply] at hp
  change p ((orientation b)⁻¹ (stickerAt (pivot k))) = _ at hp
  rw [hs, ht, ← model.edge_agrees] at hp
  have he := edgeSticker_injective hp
  have hpiece : model.edge.piece (beltPiece b k) = (projectedEdge b d k).1 :=
    congrArg Prod.fst he
  have hflip : sourceOrientation b + model.edge.flip (beltPiece b k) =
      sourceOrientation b + (projectedEdge b d k).2 := congrArg Prod.snd he
  simpa only [EdgeAction.onSticker, zero_add] using Prod.ext hpiece (add_left_cancel hflip)

private theorem cornerAddress_mem (i : CornerIndex) : cornerAddress (i, 0) ∈ cornerMarks := by
  fin_cases i <;> decide +kernel

theorem fixes_corner_stickers {p : PositionPerm} (model : CubieModel p)
    (h : ∀ i ∈ cornerMarks, p (stickerAt i) = stickerAt i) :
    ∀ e : CornerSticker, p (cornerSticker e) = cornerSticker e := by
  intro ⟨i, o⟩
  have hzero := h (cornerAddress (i, 0)) (cornerAddress_mem i)
  rw [cornerAddress_agrees, ← model.corner_agrees] at hzero
  have he := cornerSticker_injective hzero
  simp only [CornerAction.onSticker, zero_add, Prod.mk.injEq] at he
  rw [← model.corner_agrees, CornerAction.onSticker, he.1, he.2, add_zero]

private def checkCornerTransport (b : Fin 3) : Bool :=
  cornerMarks.all fun i =>
    let s := (orientation b)⁻¹ (stickerAt i)
    (cornerSticker (cornerCode s)).val == s.val

set_option maxRecDepth 8192 in
private theorem cornerTransportChecked (b : Fin 3) : checkCornerTransport b = true := by
  fin_cases b <;> decide +kernel

theorem reorient_fixes_corners {p : PositionPerm} (model : CubieModel p)
    (h : ∀ i ∈ cornerMarks, p (stickerAt i) = stickerAt i)
    (b : Fin 3) {i : Fin 54} (hi : i ∈ cornerMarks) :
    reorient b p (stickerAt i) = stickerAt i := by
  have he := Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp (cornerTransportChecked b) i hi))
  have hp := fixes_corner_stickers model h (cornerCode ((orientation b)⁻¹ (stickerAt i)))
  rw [he] at hp
  simp only [reorient, Equiv.Perm.mul_apply, hp]
  exact (orientation b).apply_symm_apply _

end Rubik.Cube.Odd.HTM.DiameterOrbit.Belts
