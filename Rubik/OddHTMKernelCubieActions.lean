module

public import Rubik.OddHTMKernelCubieMoves
import Mathlib.Tactic

/-! Every reachable sticker position has a cubie action with balanced
orientations, matching corner and edge parity, and fixed centers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

def inverseCorner (a : CornerAction) : CornerAction :=
  ⟨a.piece.symm, fun i => -a.twist (a.piece.symm i), by
    rw [Finset.sum_neg_distrib, Equiv.sum_comp a.piece.symm a.twist, a.balanced, neg_zero]⟩

theorem apply_inverseCorner (a : CornerAction) (e : CornerSticker) :
    a.onSticker ((inverseCorner a).onSticker e) = e := by
  rcases e with ⟨i, b⟩
  simp [CornerAction.onSticker, inverseCorner, add_assoc]

def inverseEdge (a : EdgeAction) : EdgeAction :=
  ⟨a.piece.symm, fun i => -a.flip (a.piece.symm i), by
    rw [Finset.sum_neg_distrib, Equiv.sum_comp a.piece.symm a.flip, a.even, neg_zero]⟩

theorem apply_inverseEdge (a : EdgeAction) (e : EdgeSticker) :
    a.onSticker ((inverseEdge a).onSticker e) = e := by
  rcases e with ⟨i, b⟩
  simp only [EdgeAction.onSticker, inverseEdge, Equiv.apply_symm_apply, add_assoc,
    neg_add_cancel, add_zero]

structure CubieModel (p : PositionPerm) where
  corner : CornerAction
  edge : EdgeAction
  sign_eq : Equiv.Perm.sign corner.piece = Equiv.Perm.sign edge.piece
  corner_agrees : ∀ e, cornerSticker (corner.onSticker e) = p (cornerSticker e)
  edge_agrees : ∀ e, edgeSticker (edge.onSticker e) = p (edgeSticker e)
  center_fixed : ∀ s, pieceArity s = 1 → p s = s

def CubieModel.one : CubieModel 1 where
  corner := CornerAction.id
  edge := EdgeAction.id
  sign_eq := by simp [CornerAction.id, EdgeAction.id]
  corner_agrees _ := by simp [CornerAction.onSticker, CornerAction.id]
  edge_agrees _ := by simp [EdgeAction.onSticker, EdgeAction.id]
  center_fixed _ _ := rfl

def CubieModel.turn (t : Fin 18) : CubieModel (action (turnAt t)) where
  corner := cornerMove t
  edge := edgeMove t
  sign_eq := (cubieMove t).sign_eq (cubieMove_valid t)
  corner_agrees := cornerMove_agrees t
  edge_agrees := edgeMove_agrees t
  center_fixed := move_fixes_center t

def CubieModel.mul {p q : PositionPerm} (a : CubieModel p) (b : CubieModel q) : CubieModel (p * q) where
  corner := a.corner.comp b.corner
  edge := a.edge.comp b.edge
  sign_eq := by
    simp only [CornerAction.comp, EdgeAction.comp, map_mul, a.sign_eq, b.sign_eq]
  corner_agrees e := by
    rw [CornerAction.comp_apply, a.corner_agrees, b.corner_agrees]
    rfl
  edge_agrees e := by
    rw [EdgeAction.comp_apply, a.edge_agrees, b.edge_agrees]
    rfl
  center_fixed s hs := by
    change p (q s) = s
    rw [b.center_fixed s hs, a.center_fixed s hs]

def CubieModel.inv {p : PositionPerm} (a : CubieModel p) : CubieModel p⁻¹ where
  corner := inverseCorner a.corner
  edge := inverseEdge a.edge
  sign_eq := by
    change Equiv.Perm.sign a.corner.piece⁻¹ = Equiv.Perm.sign a.edge.piece⁻¹
    rw [map_inv, map_inv, a.sign_eq]
  corner_agrees e := by
    apply p.injective
    rw [← a.corner_agrees, apply_inverseCorner]
    exact (p.apply_symm_apply _).symm
  edge_agrees e := by
    apply p.injective
    rw [← a.edge_agrees, apply_inverseEdge]
    exact (p.apply_symm_apply _).symm
  center_fixed s hs := by
    apply p.injective
    exact (p.apply_symm_apply s).trans (a.center_fixed s hs).symm

theorem cubeGroup_cubies {p : PositionPerm} (hp : p ∈ cubeGroup) : Nonempty (CubieModel p) := by
  refine Subgroup.closure_induction (p := fun p _ => Nonempty (CubieModel p))
    ?_ ⟨CubieModel.one⟩ (fun _ _ _ _ ⟨a⟩ ⟨b⟩ => ⟨a.mul b⟩)
    (fun _ _ ⟨a⟩ => ⟨a.inv⟩) hp
  intro p hp
  change p ∈ turns.map action at hp
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨i, rfl⟩ := turnAt_surjective t
  exact ⟨CubieModel.turn i⟩

end Rubik.Cube.Odd.HTM.WordCertificate
