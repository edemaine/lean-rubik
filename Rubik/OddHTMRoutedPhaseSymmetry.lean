module

public import Rubik.OddHTMRoutedPhaseCornerCover
public import Rubik.OddHTMCoverView
import Rubik.OddHTMJobReachable
import Mathlib.Tactic

/-! Axial conjugation and inversion transport full rows without inspecting any
of their individual edge or middle coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

private def labelCheck (s : PositionPerm) (a : Equiv.Perm Axis) : Bool :=
  referenceStickers.all fun x => phaseLabel (s x) == (phaseLabel x).map a

private def cornerStickerCheck (s : PositionPerm) : Bool :=
  (markedStickers 3 .y).all fun x => (markedStickers 3 .y).contains (s x)

private def axialCheck (s : PositionPerm) : Bool :=
  ((labelCheck s 1 || labelCheck s (Equiv.swap .x .z)) && cornerStickerCheck s) &&
    cornerStickerCheck s⁻¹

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem axialChecked : axialSymmetries.all axialCheck = true := by
  decide +kernel

theorem axialCorners_mem {s : PositionPerm} (hs : s ∈ axialSymmetries) :
    (∀ x ∈ markedStickers 3 .y, s x ∈ markedStickers 3 .y) ∧
      (∀ x ∈ markedStickers 3 .y, s.symm x ∈ markedStickers 3 .y) := by
  have h := List.all_eq_true.mp axialChecked s hs
  simp only [axialCheck, Bool.and_eq_true, cornerStickerCheck, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.2, h.2⟩

/-- Restrict an axial symmetry to the indexed corner stickers. -/
def axialCornerPerm (s : PositionPerm) (hs : s ∈ axialSymmetries) : Equiv.Perm (Fin 8) :=
  phaseCornerIndex.permCongr
    { toFun := fun x => ⟨s x.val, (axialCorners_mem hs).1 x.val x.property⟩
      invFun := fun x => ⟨s.symm x.val, (axialCorners_mem hs).2 x.val x.property⟩
      left_inv := fun x => Subtype.ext (s.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (s.apply_symm_apply x.val) }

private theorem axial_phaseLabel {s : PositionPerm} (hs : s ∈ axialSymmetries) :
    ∃ a : Equiv.Perm Axis, ∀ x, phaseLabel (s x) = (phaseLabel x).map a := by
  have h := List.all_eq_true.mp axialChecked s hs
  simp only [axialCheck, Bool.and_eq_true, Bool.or_eq_true, labelCheck, List.all_eq_true] at h
  rcases h.1.1 with h | h
  · exact ⟨1, fun x => beq_iff_eq.mp (h x (mem_referenceStickers x))⟩
  · exact ⟨Equiv.swap .x .z, fun x => beq_iff_eq.mp (h x (mem_referenceStickers x))⟩

private theorem backwardAxial_mem {s : PositionPerm} (hs : s ∈ axialSymmetries)
    (g : preservedPhase) : s⁻¹ * g.val * s ∈ preservedPhase := by
  constructor
  · obtain ⟨w, hw⟩ := cubeGroup_word g.property.1
    obtain ⟨u, _, hu⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter hs)) w
    rw [hw, inv_inv] at hu
    rw [← hu]
    exact word_mem_cubeGroup u
  · obtain ⟨a, ha⟩ := axial_phaseLabel hs
    intro x
    change phaseLabel (s.symm (g.val (s x))) = phaseLabel x
    have h := g.property.2 (s x)
    rw [← s.apply_symm_apply (g.val (s x)), ha, ha] at h
    exact Option.map_injective a.injective h

private def backwardAxial (s : PositionPerm) (hs : s ∈ axialSymmetries)
    (g : preservedPhase) : preservedPhase :=
  ⟨s⁻¹ * g.val * s, backwardAxial_mem hs g⟩

private theorem backwardAxial_corners (s : PositionPerm) (hs : s ∈ axialSymmetries)
    (g : preservedPhase) :
    corners (backwardAxial s hs g) =
      (axialCornerPerm s hs)⁻¹ * corners g * axialCornerPerm s hs := by
  apply Equiv.ext
  intro i
  have conjugateInverse (p : Equiv.Perm (Mark 3 .y)) (j : Fin 8) :
      (phaseCornerIndex.permCongr p)⁻¹ j =
        phaseCornerIndex (p.symm (phaseCornerIndex.symm j)) := rfl
  simp only [axialCornerPerm, Equiv.Perm.mul_apply, markedAction, MonoidHom.coe_mk,
    OneHom.coe_mk, conjugateInverse, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def axialCornerPull (s : PositionPerm) (hs : s ∈ axialSymmetries) (c : Fin 40320) :
    Fin 40320 :=
  (permIndex 8) ((axialCornerPerm s hs)⁻¹ * (permIndex 8).symm c * axialCornerPerm s hs)

def inverseCornerPull (c : Fin 40320) : Fin 40320 :=
  (permIndex 8) ((permIndex 8).symm c)⁻¹

theorem RowSound.full_axial {r : Nat} {c : Fin 40320} {s : PositionPerm}
    (hs : s ∈ axialSymmetries) (row : RowSound r (axialCornerPull s hs c) physicalBits) :
    RowSound r c physicalBits := by
  intro g hc _
  let h := backwardAxial s hs g
  have hrank : (PairedPhaseTwo.coords h).1 = axialCornerPull s hs c := by
    change (permIndex 8) (corners h) = _
    have hg : corners g = (permIndex 8).symm c := ((permIndex 8).symm_apply_eq.mpr hc.symm).symm
    rw [backwardAxial_corners, hg]
    rfl
  have reach := row h hrank
    (physicalBits_marked (PairedPhaseTwo.coords h).2.1 (PairedPhaseTwo.coords h).2.2)
  have solve : SolvedBy r h.val := by
    simpa only [one_mul, inv_inv] using solvedBy_inverse reach.2
  have target := solvedBy_conjugate (List.mem_of_mem_filter hs) solve
  change SolvedBy r (s * (s⁻¹ * g.val * s) * s⁻¹) at target
  refine ⟨g.property.2, ?_⟩
  rw [show s * (s⁻¹ * g.val * s) * s⁻¹ = g.val by group] at target
  simpa only [one_mul] using solvedBy_inverse target

theorem RowSound.full_inverse {r : Nat} {c : Fin 40320}
    (row : RowSound r (inverseCornerPull c) physicalBits) : RowSound r c physicalBits := by
  intro g hc _
  have hrank : (PairedPhaseTwo.coords g⁻¹).1 = inverseCornerPull c := by
    change (permIndex 8) (corners g⁻¹) = _
    have hg : corners g = (permIndex 8).symm c := ((permIndex 8).symm_apply_eq.mpr hc.symm).symm
    rw [map_inv, hg]
    rfl
  have reach := row g⁻¹ hrank
    (physicalBits_marked (PairedPhaseTwo.coords g⁻¹).2.1 (PairedPhaseTwo.coords g⁻¹).2.2)
  have solve := reach.2
  change SolvedBy r (1 * g.val⁻¹⁻¹) at solve
  refine ⟨g.property.2, ?_⟩
  simpa only [one_mul, inv_inv] using solvedBy_inverse solve

/-- A pull uses left multiplication, or right multiplication via inversion. -/
def pullCornerStep (move : Fin 10 × Bool) (c : Fin 40320) : Fin 40320 :=
  if move.2 then
    inverseCornerPull (recordedMoves[move.1.val].pull.corner (inverseCornerPull c))
  else recordedMoves[move.1.val].pull.corner c

def pullCornerPath (path : List (Fin 10 × Bool)) (c : Fin 40320) : Fin 40320 :=
  path.foldl (fun prior move => pullCornerStep move prior) c

theorem RowSound.full_corner_step {r : Nat} {c : Fin 40320} (move : Fin 10 × Bool)
    (row : RowSound r (pullCornerStep move c) physicalBits) :
    RowSound (r + 1) c physicalBits := by
  rcases move with ⟨i, right⟩
  cases right
  · exact RowSound.full_corner_path row [i] rfl
  · apply RowSound.full_inverse
    exact RowSound.full_corner_path (RowSound.full_inverse row) [i] rfl

theorem RowSound.full_corner_steps {r : Nat} {seed target : Fin 40320}
    (row : RowSound r seed physicalBits) (path : List (Fin 10 × Bool))
    (hp : pullCornerPath path target = seed) :
    RowSound (r + path.length) target physicalBits := by
  induction path generalizing target with
  | nil =>
    change target = seed at hp
    subst target
    simpa only [List.length_nil, Nat.add_zero] using row
  | cons move path ih =>
    have h : pullCornerPath path (pullCornerStep move target) = seed := hp
    have step := RowSound.full_corner_step move (ih h)
    simpa only [List.length_cons, Nat.add_assoc] using step

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
