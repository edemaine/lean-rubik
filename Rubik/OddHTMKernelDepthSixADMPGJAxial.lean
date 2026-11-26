module

public import Rubik.OddHTMKernelDepthSixADMPGJKey
public import Rubik.OddHTMRoutedPhaseOrbitRows
import Mathlib.Tactic

/-! Record the phase-two adjustments for the eight phase-preserving axial symmetries of ADMPGJ. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixADMPGJAxialSlots : Vector (Fin 16) 8 := #v[0, 1, 3, 5, 8, 9, 11, 13]

def depthSixADMPGJAxialSlot (a : Fin 8) : Fin 16 := depthSixADMPGJAxialSlots[a.val]

def depthSixADMPGJPosition : PositionPerm := eval action (depthSixADMPGJBase.map turnAt)

theorem depthSixADMPGJPhase_fixed (a : Fin 8) :
    phaseOne ((axialSlot (depthSixADMPGJAxialSlot a)).val⁻¹ * depthSixADMPGJPosition * (axialSlot (depthSixADMPGJAxialSlot a)).val) =
      phaseOne depthSixADMPGJPosition := by
  fin_cases a <;> decide +kernel

def depthSixADMPGJAxialAdjustment (a : Fin 8) : preservedPhase := by
  let s := (axialSlot (depthSixADMPGJAxialSlot a)).val
  let p := depthSixADMPGJPosition
  refine ⟨p⁻¹ * (s⁻¹ * p * s), ?_, phaseOne_eq_iff.mp (depthSixADMPGJPhase_fixed a)⟩
  have baseInCube : p ∈ cubeGroup := word_mem_cubeGroup (depthSixADMPGJBase.map turnAt)
  have sym : s ∈ symmetries := List.mem_of_mem_filter (axialSlot (depthSixADMPGJAxialSlot a)).property
  obtain ⟨w, _, eq⟩ := word_conjugate (symmetries_inv sym) (depthSixADMPGJBase.map turnAt)
  rw [inv_inv] at eq
  change eval action w = s⁻¹ * p * s at eq
  exact cubeGroup.mul_mem (cubeGroup.inv_mem baseInCube) (eq ▸ word_mem_cubeGroup w)

theorem depthSixADMPGJAxialAdjustment_correct (a : Fin 8) :
    depthSixADMPGJPosition * (depthSixADMPGJAxialAdjustment a).val =
      (axialSlot (depthSixADMPGJAxialSlot a)).val⁻¹ * depthSixADMPGJPosition * (axialSlot (depthSixADMPGJAxialSlot a)).val := by
  change _ * (depthSixADMPGJPosition⁻¹ * _) = _
  simp [← mul_assoc]

def depthSixADMPGJAxialImages (a : Fin 8) : Vector (Fin 8) 8 :=
  (#v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[6, 7, 4, 5, 2, 3, 0, 1],
  ] : Vector (Vector (Fin 8) 8) 8)[a.val]

theorem depthSixADMPGJAxialImages_correct (a : Fin 8) (i : Fin 8) :
    (depthSixADMPGJAxialImages a)[i.val] = corners (depthSixADMPGJAxialAdjustment a) i := by
  suffices checked : (List.finRange 8).all (fun j =>
      (depthSixADMPGJAxialImages a)[j.val] == corners (depthSixADMPGJAxialAdjustment a) j) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
  fin_cases a <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
