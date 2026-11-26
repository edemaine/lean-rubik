module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage30Slice0_checked :
    checkDepthSixAHNHNARepairSlice 30 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage30_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 30 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage30Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage31Slice0_checked :
    checkDepthSixAHNHNARepairSlice 31 0 37 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage31Slice1_checked :
    checkDepthSixAHNHNARepairSlice 31 37 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage31Slice2_checked :
    checkDepthSixAHNHNARepairSlice 31 45 19 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage31_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 31 slot = true := by
  by_cases h0 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage31Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage31Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage31Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage32Slice0_checked :
    checkDepthSixAHNHNARepairSlice 32 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage32_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 32 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage32Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage33Slice0_checked :
    checkDepthSixAHNHNARepairSlice 33 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage33Slice1_checked :
    checkDepthSixAHNHNARepairSlice 33 38 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage33Slice2_checked :
    checkDepthSixAHNHNARepairSlice 33 39 25 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage33_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 33 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage33Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 39
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage33Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage33Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage34Slice0_checked :
    checkDepthSixAHNHNARepairSlice 34 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage34_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 34 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage34Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage35Slice0_checked :
    checkDepthSixAHNHNARepairSlice 35 0 28 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage35Slice1_checked :
    checkDepthSixAHNHNARepairSlice 35 28 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage35Slice2_checked :
    checkDepthSixAHNHNARepairSlice 35 43 21 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage35_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 35 slot = true := by
  by_cases h0 : slot.val < 28
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage35Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage35Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage35Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch5_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 5 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage30_checked slot
  · exact depthSixAHNHNARepairPage31_checked slot
  · exact depthSixAHNHNARepairPage32_checked slot
  · exact depthSixAHNHNARepairPage33_checked slot
  · exact depthSixAHNHNARepairPage34_checked slot
  · exact depthSixAHNHNARepairPage35_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
