module

public import Rubik.OddHTMKernelDepthSixADMPADKey
public import Rubik.OddHTMRoutedPhaseOrbitRows
import Mathlib.Tactic

/-! Record the phase-two adjustments for all axial symmetries of ADMPAD. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixADMPADPosition : PositionPerm := eval action (depthSixADMPADBase.map turnAt)

theorem depthSixADMPADPhase_fixed (a : Fin 16) :
    phaseOne ((axialSlot a).val⁻¹ * depthSixADMPADPosition * (axialSlot a).val) =
      phaseOne depthSixADMPADPosition := by
  fin_cases a <;> decide +kernel

def depthSixADMPADAxialAdjustment (a : Fin 16) : preservedPhase := by
  let s := (axialSlot a).val
  let p := depthSixADMPADPosition
  refine ⟨p⁻¹ * (s⁻¹ * p * s), ?_, phaseOne_eq_iff.mp (depthSixADMPADPhase_fixed a)⟩
  have baseInCube : p ∈ cubeGroup := word_mem_cubeGroup (depthSixADMPADBase.map turnAt)
  have sym : s ∈ symmetries := List.mem_of_mem_filter (axialSlot a).property
  obtain ⟨w, _, eq⟩ := word_conjugate (symmetries_inv sym) (depthSixADMPADBase.map turnAt)
  rw [inv_inv] at eq
  change eval action w = s⁻¹ * p * s at eq
  exact cubeGroup.mul_mem (cubeGroup.inv_mem baseInCube) (eq ▸ word_mem_cubeGroup w)

theorem depthSixADMPADAxialAdjustment_correct (a : Fin 16) :
    depthSixADMPADPosition * (depthSixADMPADAxialAdjustment a).val =
      (axialSlot a).val⁻¹ * depthSixADMPADPosition * (axialSlot a).val := by
  change _ * (depthSixADMPADPosition⁻¹ * _) = _
  simp [← mul_assoc]

def depthSixADMPADAxialImages (a : Fin 16) : Vector (Fin 8) 8 :=
  (#v[
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[0, 1, 2, 3, 4, 5, 6, 7],
  #v[5, 4, 7, 6, 1, 0, 3, 2],
  #v[5, 4, 7, 6, 1, 0, 3, 2]
  ] : Vector (Vector (Fin 8) 8) 16)[a.val]

theorem depthSixADMPADAxialImages_correct (a : Fin 16) (i : Fin 8) :
    (depthSixADMPADAxialImages a)[i.val] = corners (depthSixADMPADAxialAdjustment a) i := by
  suffices checked : (List.finRange 8).all (fun j =>
      (depthSixADMPADAxialImages a)[j.val] == corners (depthSixADMPADAxialAdjustment a) j) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
  fin_cases a <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
