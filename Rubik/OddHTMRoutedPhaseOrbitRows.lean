module

public import Rubik.OddHTMKernelPhase17Orbit
import Mathlib.Tactic

/-! Transport a subgroup row under axial symmetry and inversion using its corner
and outer-edge indices. The outer-edge index retains the parity choice. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem markedPermInverse {α : Type} {n : Nat} (e : α ≃ Fin n)
    (p : Equiv.Perm α) (i : Fin n) : (e.permCongr p)⁻¹ i = e (p.symm (e.symm i)) := rfl

def phaseRowOrbit (a : Fin 16) (invert : Bool) (g : preservedPhase) : preservedPhase :=
  axialConjugate (axialSlot a) (if invert then g⁻¹ else g)

private theorem axialCornerRank (a : Fin 16) (g : preservedPhase) :
    corners (axialConjugate (axialSlot a) g) =
      (indexedAxialPerm a)⁻¹ * corners g * indexedAxialPerm a := by
  rw [indexedAxialPerm_correct]
  apply Equiv.ext
  intro j
  change
    phaseCornerIndex ⟨(axialAt a).symm (g.val (axialAt a (phaseCornerIndex.symm j).val)), _⟩ =
      _
  simp only [axialCornerPerm, Equiv.Perm.mul_apply, markedAction, MonoidHom.coe_mk,
    OneHom.coe_mk, markedPermInverse, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem phaseRowOrbit_corner (a : Fin 16) (invert : Bool) (g : preservedPhase) :
    (PairedPhaseTwo.coords (phaseRowOrbit a invert g)).1 =
      orbitCornerPull a invert (PairedPhaseTwo.coords g).1 := by
  change (permIndex 8) (corners (axialConjugate (axialSlot a) (if invert then g⁻¹ else g))) =
    (permIndex 8) ((indexedAxialPerm a)⁻¹ *
      (if invert then ((permIndex 8).symm ((permIndex 8) (corners g)))⁻¹
       else (permIndex 8).symm ((permIndex 8) (corners g))) * indexedAxialPerm a)
  rw [axialCornerRank, Equiv.symm_apply_apply]
  cases invert <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv]

private def edgeMarksCheck (a : Fin 16) : Bool :=
  (markedStickers 2 .y).all fun x =>
    (markedStickers 2 .y).contains ((axialAt a) x) &&
      (markedStickers 2 .y).contains ((axialAt a).symm x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem edgeMarks_checked (a : Fin 16) : edgeMarksCheck a = true := by
  fin_cases a <;> decide +kernel

theorem axialEdgeMarks (a : Fin 16) (x : Mark 2 .y) :
    axialAt a x.val ∈ markedStickers 2 .y ∧ (axialAt a).symm x.val ∈ markedStickers 2 .y := by
  have h := List.all_eq_true.mp (edgeMarks_checked a) x.val x.property
  simpa only [Bool.and_eq_true, List.contains_iff_mem] using h

def axialOuterEdgePerm (a : Fin 16) : Equiv.Perm (Fin 8) :=
  phaseEdgeIndex.permCongr
    { toFun := fun x => ⟨axialAt a x.val, (axialEdgeMarks a x).1⟩
      invFun := fun x => ⟨(axialAt a).symm x.val, (axialEdgeMarks a x).2⟩
      left_inv := fun x => Subtype.ext ((axialAt a).symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext ((axialAt a).apply_symm_apply x.val) }

def orbitRawEdgePull (a : Fin 16) (invert : Bool) (e : Fin 40320) : Fin 40320 :=
  let p := (permIndex 8).symm e
  let s := axialOuterEdgePerm a
  (permIndex 8) (s⁻¹ * (if invert then p⁻¹ else p) * s)

private theorem axialOuterEdgeRank (a : Fin 16) (g : preservedPhase) :
    edges (axialConjugate (axialSlot a) g) =
      (axialOuterEdgePerm a)⁻¹ * edges g * axialOuterEdgePerm a := by
  apply Equiv.ext
  intro j
  change
    phaseEdgeIndex ⟨(axialAt a).symm (g.val (axialAt a (phaseEdgeIndex.symm j).val)), _⟩ =
      _
  simp only [axialOuterEdgePerm, Equiv.Perm.mul_apply, markedAction, MonoidHom.coe_mk,
    OneHom.coe_mk, markedPermInverse, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem phaseRowOrbit_edge (a : Fin 16) (invert : Bool) (g : preservedPhase) :
    (permIndex 8) (edges (phaseRowOrbit a invert g)) =
      orbitRawEdgePull a invert ((permIndex 8) (edges g)) := by
  unfold phaseRowOrbit orbitRawEdgePull
  rw [axialOuterEdgeRank, Equiv.symm_apply_apply]
  cases invert <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_inv]

theorem phaseRowOrbit_hit {a : Fin 16} {invert : Bool} {g : preservedPhase} {radius : Nat}
    (hit : CosetHit 1 radius (phaseRowOrbit a invert g).val) : CosetHit 1 radius g.val := by
  let p := if invert then g⁻¹ else g
  let s := (axialSlot a).val
  have target := solvedBy_conjugate (List.mem_of_mem_filter (axialSlot a).property) hit.2
  change SolvedBy radius (s * (1 * (s⁻¹ * p.val * s)⁻¹) * s⁻¹) at target
  have back : s * (1 * (s⁻¹ * p.val * s)⁻¹) * s⁻¹ = p.val⁻¹ := by group
  rw [back] at target
  refine ⟨g.property.2, ?_⟩
  cases invert
  · simpa only [p, Bool.false_eq_true, ite_false, one_mul] using target
  · simpa only [p, ite_true, Subgroup.coe_inv, inv_inv, one_mul] using solvedBy_inverse target

theorem RowSound.pull_orbit {radius : Nat} {corner : Fin 40320} {bits source : Nat}
    (a : Fin 16) (invert : Bool)
    (row : RowSound radius (orbitCornerPull a invert corner) source)
    (pull : ∀ g : preservedPhase,
      bits.testBit (bitIndex (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2) = true →
      source.testBit (bitIndex (PairedPhaseTwo.coords (phaseRowOrbit a invert g)).2.1
        (PairedPhaseTwo.coords (phaseRowOrbit a invert g)).2.2) = true) :
    RowSound radius corner bits := by
  intro g h mark
  exact phaseRowOrbit_hit (a := a) (invert := invert) (row _ (by rw [phaseRowOrbit_corner, h]) (pull g mark))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
