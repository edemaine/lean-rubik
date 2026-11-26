module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage438Slice0_checked :
    checkDepthSixAHNHNARepairSlice 438 0 9 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage438Slice1_checked :
    checkDepthSixAHNHNARepairSlice 438 9 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage438Slice2_checked :
    checkDepthSixAHNHNARepairSlice 438 23 41 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage438_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 438 slot = true := by
  by_cases h0 : slot.val < 9
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage438Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 23
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage438Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage438Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage439Slice0_checked :
    checkDepthSixAHNHNARepairSlice 439 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage439_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 439 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage439Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage440Slice0_checked :
    checkDepthSixAHNHNARepairSlice 440 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage440_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 440 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage440Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage441Slice0_checked :
    checkDepthSixAHNHNARepairSlice 441 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage441_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 441 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage441Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage442Slice0_checked :
    checkDepthSixAHNHNARepairSlice 442 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage442_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 442 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage442Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage443Slice0_checked :
    checkDepthSixAHNHNARepairSlice 443 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage443_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 443 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage443Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch73_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 73 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage438_checked slot
  · exact depthSixAHNHNARepairPage439_checked slot
  · exact depthSixAHNHNARepairPage440_checked slot
  · exact depthSixAHNHNARepairPage441_checked slot
  · exact depthSixAHNHNARepairPage442_checked slot
  · exact depthSixAHNHNARepairPage443_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
