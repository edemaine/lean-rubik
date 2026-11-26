module

public import Rubik.OddHTMKernelDepthSixADMBHOKey
public import Rubik.OddHTMRoutedPhaseOrbitRows
import Mathlib.Tactic

/-! Record the phase-two adjustments for the two phase-preserving axial symmetries of ADMBHO. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixADMBHOAxialSlots : Vector (Fin 16) 2 := #v[0, 1]

def depthSixADMBHOAxialSlot (a : Fin 2) : Fin 16 := depthSixADMBHOAxialSlots[a.val]

def depthSixADMBHOPosition : PositionPerm := eval action (depthSixADMBHOBase.map turnAt)

theorem depthSixADMBHOPhase_fixed (a : Fin 2) :
    phaseOne ((axialSlot (depthSixADMBHOAxialSlot a)).val⁻¹ * depthSixADMBHOPosition * (axialSlot (depthSixADMBHOAxialSlot a)).val) =
      phaseOne depthSixADMBHOPosition := by
  fin_cases a <;> decide +kernel

def depthSixADMBHOAxialAdjustment (a : Fin 2) : preservedPhase := by
  let s := (axialSlot (depthSixADMBHOAxialSlot a)).val
  let p := depthSixADMBHOPosition
  refine ⟨p⁻¹ * (s⁻¹ * p * s), ?_, phaseOne_eq_iff.mp (depthSixADMBHOPhase_fixed a)⟩
  have baseInCube : p ∈ cubeGroup := word_mem_cubeGroup (depthSixADMBHOBase.map turnAt)
  have sym : s ∈ symmetries := List.mem_of_mem_filter (axialSlot (depthSixADMBHOAxialSlot a)).property
  obtain ⟨w, _, eq⟩ := word_conjugate (symmetries_inv sym) (depthSixADMBHOBase.map turnAt)
  rw [inv_inv] at eq
  change eval action w = s⁻¹ * p * s at eq
  exact cubeGroup.mul_mem (cubeGroup.inv_mem baseInCube) (eq ▸ word_mem_cubeGroup w)

theorem depthSixADMBHOAxialAdjustment_correct (a : Fin 2) :
    depthSixADMBHOPosition * (depthSixADMBHOAxialAdjustment a).val =
      (axialSlot (depthSixADMBHOAxialSlot a)).val⁻¹ * depthSixADMBHOPosition * (axialSlot (depthSixADMBHOAxialSlot a)).val := by
  change _ * (depthSixADMBHOPosition⁻¹ * _) = _
  simp [← mul_assoc]

def depthSixADMBHOAxialImages (a : Fin 2) : Vector (Fin 8) 8 :=
  (#v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[7, 1, 2, 6, 3, 0, 4, 5],
  ] : Vector (Vector (Fin 8) 8) 2)[a.val]

theorem depthSixADMBHOAxialImages_correct (a : Fin 2) (i : Fin 8) :
    (depthSixADMBHOAxialImages a)[i.val] = corners (depthSixADMBHOAxialAdjustment a) i := by
  suffices checked : (List.finRange 8).all (fun j =>
      (depthSixADMBHOAxialImages a)[j.val] == corners (depthSixADMBHOAxialAdjustment a) j) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
  fin_cases a <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
