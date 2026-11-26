module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage504Slice0_checked :
    checkDepthSixAHNHNARepairSlice 504 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage504_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 504 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage504Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage505Slice0_checked :
    checkDepthSixAHNHNARepairSlice 505 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage505_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 505 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage505Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage506Slice0_checked :
    checkDepthSixAHNHNARepairSlice 506 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage506_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 506 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage506Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage507Slice0_checked :
    checkDepthSixAHNHNARepairSlice 507 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage507_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 507 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage507Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage508Slice0_checked :
    checkDepthSixAHNHNARepairSlice 508 0 29 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage508Slice1_checked :
    checkDepthSixAHNHNARepairSlice 508 29 35 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage508_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 508 slot = true := by
  by_cases h0 : slot.val < 29
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage508Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage508Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage509Slice0_checked :
    checkDepthSixAHNHNARepairSlice 509 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage509_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 509 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage509Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch84_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 84 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage504_checked slot
  · exact depthSixAHNHNARepairPage505_checked slot
  · exact depthSixAHNHNARepairPage506_checked slot
  · exact depthSixAHNHNARepairPage507_checked slot
  · exact depthSixAHNHNARepairPage508_checked slot
  · exact depthSixAHNHNARepairPage509_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
