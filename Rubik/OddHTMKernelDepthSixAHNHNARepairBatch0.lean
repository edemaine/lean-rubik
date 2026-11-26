module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage0Slice0_checked :
    checkDepthSixAHNHNARepairSlice 0 0 23 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage0Slice1_checked :
    checkDepthSixAHNHNARepairSlice 0 23 41 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage0_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 0 slot = true := by
  by_cases h0 : slot.val < 23
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage0Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage0Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage1Slice0_checked :
    checkDepthSixAHNHNARepairSlice 1 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage1_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 1 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage1Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage2Slice0_checked :
    checkDepthSixAHNHNARepairSlice 2 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage2_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 2 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage2Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage3Slice0_checked :
    checkDepthSixAHNHNARepairSlice 3 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage3_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 3 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage3Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage4Slice0_checked :
    checkDepthSixAHNHNARepairSlice 4 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage4_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 4 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage4Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage5Slice0_checked :
    checkDepthSixAHNHNARepairSlice 5 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage5_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 5 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage5Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch0_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 0 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage0_checked slot
  · exact depthSixAHNHNARepairPage1_checked slot
  · exact depthSixAHNHNARepairPage2_checked slot
  · exact depthSixAHNHNARepairPage3_checked slot
  · exact depthSixAHNHNARepairPage4_checked slot
  · exact depthSixAHNHNARepairPage5_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
