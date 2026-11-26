module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage24Slice0_checked :
    checkDepthSixAHNHNARepairSlice 24 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage24_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 24 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage24Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage25Slice0_checked :
    checkDepthSixAHNHNARepairSlice 25 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage25Slice1_checked :
    checkDepthSixAHNHNARepairSlice 25 38 26 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage25_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 25 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage25Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage25Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage26Slice0_checked :
    checkDepthSixAHNHNARepairSlice 26 0 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage26Slice1_checked :
    checkDepthSixAHNHNARepairSlice 26 17 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage26Slice2_checked :
    checkDepthSixAHNHNARepairSlice 26 33 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage26Slice3_checked :
    checkDepthSixAHNHNARepairSlice 26 34 30 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage26_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 26 slot = true := by
  by_cases h0 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage26Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage26Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage26Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage26Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage27Slice0_checked :
    checkDepthSixAHNHNARepairSlice 27 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage27_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 27 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage27Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage28Slice0_checked :
    checkDepthSixAHNHNARepairSlice 28 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage28_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 28 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage28Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage29Slice0_checked :
    checkDepthSixAHNHNARepairSlice 29 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage29_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 29 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage29Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch4_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 4 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage24_checked slot
  · exact depthSixAHNHNARepairPage25_checked slot
  · exact depthSixAHNHNARepairPage26_checked slot
  · exact depthSixAHNHNARepairPage27_checked slot
  · exact depthSixAHNHNARepairPage28_checked slot
  · exact depthSixAHNHNARepairPage29_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
