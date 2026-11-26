module

public import Rubik.OddHTMKernelDepthSixMHKEBPKey
public import Rubik.OddHTMRoutedPhaseOrbitRows
import Mathlib.Tactic

/-! Record the phase-two adjustments for the eight phase-preserving axial symmetries of MHKEBP. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixMHKEBPAxialSlots : Vector (Fin 16) 8 := #v[0, 1, 3, 5, 8, 9, 11, 13]

def depthSixMHKEBPAxialSlot (a : Fin 8) : Fin 16 := depthSixMHKEBPAxialSlots[a.val]

def depthSixMHKEBPPosition : PositionPerm := eval action (depthSixMHKEBPBase.map turnAt)

theorem depthSixMHKEBPPhase_fixed (a : Fin 8) :
    phaseOne ((axialSlot (depthSixMHKEBPAxialSlot a)).val⁻¹ * depthSixMHKEBPPosition * (axialSlot (depthSixMHKEBPAxialSlot a)).val) =
      phaseOne depthSixMHKEBPPosition := by
  fin_cases a <;> decide +kernel

def depthSixMHKEBPAxialAdjustment (a : Fin 8) : preservedPhase := by
  let s := (axialSlot (depthSixMHKEBPAxialSlot a)).val
  let p := depthSixMHKEBPPosition
  refine ⟨p⁻¹ * (s⁻¹ * p * s), ?_, phaseOne_eq_iff.mp (depthSixMHKEBPPhase_fixed a)⟩
  have baseInCube : p ∈ cubeGroup := word_mem_cubeGroup (depthSixMHKEBPBase.map turnAt)
  have sym : s ∈ symmetries := List.mem_of_mem_filter (axialSlot (depthSixMHKEBPAxialSlot a)).property
  obtain ⟨w, _, eq⟩ := word_conjugate (symmetries_inv sym) (depthSixMHKEBPBase.map turnAt)
  rw [inv_inv] at eq
  change eval action w = s⁻¹ * p * s at eq
  exact cubeGroup.mul_mem (cubeGroup.inv_mem baseInCube) (eq ▸ word_mem_cubeGroup w)

theorem depthSixMHKEBPAxialAdjustment_correct (a : Fin 8) :
    depthSixMHKEBPPosition * (depthSixMHKEBPAxialAdjustment a).val =
      (axialSlot (depthSixMHKEBPAxialSlot a)).val⁻¹ * depthSixMHKEBPPosition * (axialSlot (depthSixMHKEBPAxialSlot a)).val := by
  change _ * (depthSixMHKEBPPosition⁻¹ * _) = _
  simp [← mul_assoc]

def depthSixMHKEBPAxialImages (a : Fin 8) : Vector (Fin 8) 8 :=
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

theorem depthSixMHKEBPAxialImages_correct (a : Fin 8) (i : Fin 8) :
    (depthSixMHKEBPAxialImages a)[i.val] = corners (depthSixMHKEBPAxialAdjustment a) i := by
  suffices checked : (List.finRange 8).all (fun j =>
      (depthSixMHKEBPAxialImages a)[j.val] == corners (depthSixMHKEBPAxialAdjustment a) j) = true by
    exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
  fin_cases a <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
