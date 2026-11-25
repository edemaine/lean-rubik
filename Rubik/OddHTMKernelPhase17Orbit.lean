module

public import Rubik.OddHTMRoutedPhaseOrbit
public import Rubik.OddHTMKernelAxialRoutes
public import Rubik.OddHTMPhaseTwo17Data
import Mathlib.Tactic

/-! Inversion and axial conjugation transport partial subgroup rows when they preserve the exception set. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap KernelCover PairedPhaseTwo

private def sendsPhaseLabels (s : PositionPerm) (a : Equiv.Perm Axis) : Bool :=
  referenceStickers.all fun x => phaseLabel (s x) == (phaseLabel x).map a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem axialLabels_checked (i : Fin 16) :
    (sendsPhaseLabels (axialSlot i).val 1 ||
      sendsPhaseLabels (axialSlot i).val (Equiv.swap .x .z)) = true := by
  fin_cases i <;> decide +kernel

private theorem axialLabels (s : AxialSymmetry) :
    ∃ a : Equiv.Perm Axis, ∀ x, phaseLabel (s.val x) = (phaseLabel x).map a := by
  obtain ⟨i, rfl⟩ := axialSlot_surjective s
  rcases Bool.or_eq_true_iff.mp (axialLabels_checked i) with h | h
  · exact ⟨1, fun x => beq_iff_eq.mp (List.all_eq_true.mp h x (mem_referenceStickers x))⟩
  · exact ⟨Equiv.swap .x .z, fun x => beq_iff_eq.mp (List.all_eq_true.mp h x (mem_referenceStickers x))⟩

def axialConjugate (s : AxialSymmetry) (g : preservedPhase) : preservedPhase :=
  ⟨s.val⁻¹ * g.val * s.val, by
    constructor
    · obtain ⟨w, hw⟩ := cubeGroup_word g.property.1
      obtain ⟨v, _, hv⟩ := word_conjugate (symmetries_inv (List.mem_of_mem_filter s.property)) w
      rw [hw, inv_inv] at hv
      rw [← hv]
      exact word_mem_cubeGroup v
    · obtain ⟨a, ha⟩ := axialLabels s
      intro x
      change phaseLabel (s.val.symm (g.val (s.val x))) = phaseLabel x
      have h := g.property.2 (s.val x)
      rw [← s.val.apply_symm_apply (g.val (s.val x)), ha, ha] at h
      exact Option.map_injective a.injective h⟩

theorem axialConjugate_mul (s t : AxialSymmetry) (g : preservedPhase) :
    axialConjugate (s * t) g = axialConjugate t (axialConjugate s g) := by
  apply Subtype.ext
  change (s.val * t.val)⁻¹ * g.val * (s.val * t.val) =
    t.val⁻¹ * (s.val⁻¹ * g.val * s.val) * t.val
  group

theorem axialConjugate_cancel (s : AxialSymmetry) (g : preservedPhase) :
    axialConjugate s⁻¹ (axialConjugate s g) = g := by
  apply Subtype.ext
  change s.val⁻¹⁻¹ * (s.val⁻¹ * g.val * s.val) * s.val⁻¹ = g.val
  group

set_option maxRecDepth 4096 in
private theorem axialConjugate_corner (s : AxialSymmetry) (g : preservedPhase) :
    (PairedPhaseTwo.coords (axialConjugate s g)).1 =
      axialCornerPull s.val s.property (PairedPhaseTwo.coords g).1 := by
  change (permIndex 8) (corners (axialConjugate s g)) =
    (permIndex 8) ((axialCornerPerm s.val s.property)⁻¹ *
      (permIndex 8).symm ((permIndex 8) (corners g)) * axialCornerPerm s.val s.property)
  rw [Equiv.symm_apply_apply]
  congr 1
  apply Equiv.ext
  intro i
  have inv (p : Equiv.Perm (Mark 3 .y)) (j : Fin 8) :
      (phaseCornerIndex.permCongr p)⁻¹ j =
        phaseCornerIndex (p.symm (phaseCornerIndex.symm j)) := rfl
  simp only [axialCornerPerm, Equiv.Perm.mul_apply, markedAction, MonoidHom.coe_mk,
    OneHom.coe_mk, inv, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

def PreservesExceptions (f : preservedPhase → preservedPhase) : Prop :=
  ∀ g, rowCoords g ∈ radius17Exceptions → rowCoords (f g) ∈ radius17Exceptions

theorem axialConjugate_preservesExceptions_of_generators
    (checked : ∀ i, PreservesExceptions (axialConjugate (generator i))) (s : AxialSymmetry) :
    PreservesExceptions (axialConjugate s) := by
  have product (w : List (Fin 3)) : PreservesExceptions (axialConjugate (w.map generator).prod) := by
    induction w with
    | nil =>
      intro g hg
      have ident : axialConjugate (([] : List AxialSymmetry).prod) g = g := by
        apply Subtype.ext
        change (1 : PositionPerm)⁻¹ * g.val * 1 = g.val
        simp
      exact ident.symm ▸ hg
    | cons i w ih =>
      intro g hg
      rw [List.map_cons, List.prod_cons, axialConjugate_mul]
      exact ih _ (checked i g hg)
  obtain ⟨i, rfl⟩ := axialSlot_surjective s
  rw [← generatorWord_product i]
  exact product _

/-- A partial row proves bounds for every position outside the exception set. -/
def RemainingRowSound (c : Fin 40320) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = c →
    rowCoords g ∉ radius17Exceptions → CosetHit 1 17 g.val

theorem RemainingRowSound.of_full {c : Fin 40320} (row : RowSound 17 c physicalBits) : RemainingRowSound c := by
  intro g hc _
  exact row g hc (physicalBits_marked _ _)

theorem RemainingRowSound.axial {c : Fin 40320} (s : AxialSymmetry)
    (stable : PreservesExceptions (axialConjugate s⁻¹))
    (row : RemainingRowSound (axialCornerPull s.val s.property c)) : RemainingRowSound c := by
  intro g hc hg
  have h₁ : (PairedPhaseTwo.coords (axialConjugate s g)).1 = axialCornerPull s.val s.property c := by
    rw [axialConjugate_corner, hc]
  have h₂ : rowCoords (axialConjugate s g) ∉ radius17Exceptions := by
    intro hole
    exact hg (axialConjugate_cancel s g ▸ stable _ hole)
  have hit := row _ h₁ h₂
  have solved : SolvedBy 17 (axialConjugate s g).val⁻¹ := by simpa only [one_mul] using hit.2
  have target := solvedBy_conjugate (List.mem_of_mem_filter s.property) solved
  change SolvedBy 17 (s.val * (s.val⁻¹ * g.val * s.val)⁻¹ * s.val⁻¹) at target
  rw [show s.val * (s.val⁻¹ * g.val * s.val)⁻¹ * s.val⁻¹ = g.val⁻¹ by group] at target
  exact ⟨g.property.2, by simpa only [one_mul]⟩

theorem RemainingRowSound.inverse {c : Fin 40320} (stable : PreservesExceptions Inv.inv)
    (row : RemainingRowSound (inverseCornerPull c)) : RemainingRowSound c := by
  intro g hc hg
  have h₁ : (PairedPhaseTwo.coords g⁻¹).1 = inverseCornerPull c := by
    change (permIndex 8) (corners g⁻¹) = inverseCornerPull c
    have h : corners g = (permIndex 8).symm c := ((permIndex 8).symm_apply_eq.mpr hc.symm).symm
    rw [map_inv, h]
    rfl
  have h₂ : rowCoords g⁻¹ ∉ radius17Exceptions := fun hole => hg (inv_inv g ▸ stable _ hole)
  have solved : SolvedBy 17 g.val := by simpa only [Subgroup.coe_inv, inv_inv, one_mul] using (row _ h₁ h₂).2
  exact ⟨g.property.2, by simpa only [one_mul] using solvedBy_inverse solved⟩

theorem RemainingRowSound.orbit {c : Fin 40320} (a : Fin 16) (invert : Bool)
    (stable : PreservesExceptions (axialConjugate (axialSlot a)⁻¹))
    (stableInv : PreservesExceptions Inv.inv)
    (row : RemainingRowSound (orbitCornerPull a invert c)) : RemainingRowSound c := by
  have same : (axialSlot a).val = axialAt a := rfl
  cases invert
  · apply RemainingRowSound.axial (axialSlot a) stable
    simpa only [same, orbitCornerPull, Bool.false_eq_true, ite_false, indexedAxialPerm_correct,
      axialCornerPull] using row
  · apply RemainingRowSound.inverse stableInv
    apply RemainingRowSound.axial (axialSlot a) stable
    simpa only [same, orbitCornerPull, ite_true, indexedAxialPerm_correct, axialCornerPull,
      inverseCornerPull, Equiv.symm_apply_apply] using row

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
