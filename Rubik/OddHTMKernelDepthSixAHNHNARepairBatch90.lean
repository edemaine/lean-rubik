module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage540Slice0_checked :
    checkDepthSixAHNHNARepairSlice 540 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage540_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 540 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage540Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage541Slice0_checked :
    checkDepthSixAHNHNARepairSlice 541 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage541_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 541 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage541Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage542Slice0_checked :
    checkDepthSixAHNHNARepairSlice 542 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage542_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 542 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage542Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage543Slice0_checked :
    checkDepthSixAHNHNARepairSlice 543 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage543_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 543 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage543Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage544Slice0_checked :
    checkDepthSixAHNHNARepairSlice 544 0 36 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage544Slice1_checked :
    checkDepthSixAHNHNARepairSlice 544 36 14 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage544Slice2_checked :
    checkDepthSixAHNHNARepairSlice 544 50 14 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage544_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 544 slot = true := by
  by_cases h0 : slot.val < 36
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage544Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage544Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage544Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage545Slice0_checked :
    checkDepthSixAHNHNARepairSlice 545 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage545_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 545 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage545Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch90_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 90 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage540_checked slot
  · exact depthSixAHNHNARepairPage541_checked slot
  · exact depthSixAHNHNARepairPage542_checked slot
  · exact depthSixAHNHNARepairPage543_checked slot
  · exact depthSixAHNHNARepairPage544_checked slot
  · exact depthSixAHNHNARepairPage545_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
