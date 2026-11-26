module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage12Slice0_checked :
    checkDepthSixAHNHNARepairSlice 12 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage12_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 12 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage12Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage13Slice0_checked :
    checkDepthSixAHNHNARepairSlice 13 0 61 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage13Slice1_checked :
    checkDepthSixAHNHNARepairSlice 13 61 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage13Slice2_checked :
    checkDepthSixAHNHNARepairSlice 13 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage13_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 13 slot = true := by
  by_cases h0 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage13Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage13Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage13Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage14Slice0_checked :
    checkDepthSixAHNHNARepairSlice 14 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage14_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 14 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage14Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage15Slice0_checked :
    checkDepthSixAHNHNARepairSlice 15 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage15_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 15 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage15Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage16Slice0_checked :
    checkDepthSixAHNHNARepairSlice 16 0 51 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage16Slice1_checked :
    checkDepthSixAHNHNARepairSlice 16 51 13 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage16_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 16 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage16Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage16Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage17Slice0_checked :
    checkDepthSixAHNHNARepairSlice 17 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage17_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 17 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage17Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch2_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 2 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage12_checked slot
  · exact depthSixAHNHNARepairPage13_checked slot
  · exact depthSixAHNHNARepairPage14_checked slot
  · exact depthSixAHNHNARepairPage15_checked slot
  · exact depthSixAHNHNARepairPage16_checked slot
  · exact depthSixAHNHNARepairPage17_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
