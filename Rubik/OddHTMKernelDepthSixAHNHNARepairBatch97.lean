module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage582Slice0_checked :
    checkDepthSixAHNHNARepairSlice 582 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage582_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 582 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage582Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage583Slice0_checked :
    checkDepthSixAHNHNARepairSlice 583 0 23 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage583Slice1_checked :
    checkDepthSixAHNHNARepairSlice 583 23 25 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage583Slice2_checked :
    checkDepthSixAHNHNARepairSlice 583 48 16 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage583_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 583 slot = true := by
  by_cases h0 : slot.val < 23
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage583Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 48
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage583Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage583Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage584Slice0_checked :
    checkDepthSixAHNHNARepairSlice 584 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage584_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 584 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage584Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage585Slice0_checked :
    checkDepthSixAHNHNARepairSlice 585 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage585_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 585 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage585Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage586Slice0_checked :
    checkDepthSixAHNHNARepairSlice 586 0 51 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage586Slice1_checked :
    checkDepthSixAHNHNARepairSlice 586 51 13 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage586_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 586 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage586Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage586Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage587Slice0_checked :
    checkDepthSixAHNHNARepairSlice 587 0 51 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage587Slice1_checked :
    checkDepthSixAHNHNARepairSlice 587 51 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage587Slice2_checked :
    checkDepthSixAHNHNARepairSlice 587 52 3 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage587Slice3_checked :
    checkDepthSixAHNHNARepairSlice 587 55 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage587Slice4_checked :
    checkDepthSixAHNHNARepairSlice 587 56 8 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage587_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 587 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage587Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage587Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage587Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage587Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage587Slice4_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch97_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 97 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage582_checked slot
  · exact depthSixAHNHNARepairPage583_checked slot
  · exact depthSixAHNHNARepairPage584_checked slot
  · exact depthSixAHNHNARepairPage585_checked slot
  · exact depthSixAHNHNARepairPage586_checked slot
  · exact depthSixAHNHNARepairPage587_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
