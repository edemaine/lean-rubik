module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage18Slice0_checked :
    checkDepthSixAHNHNARepairSlice 18 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage18_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 18 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage18Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage19Slice0_checked :
    checkDepthSixAHNHNARepairSlice 19 0 61 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage19Slice1_checked :
    checkDepthSixAHNHNARepairSlice 19 61 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage19Slice2_checked :
    checkDepthSixAHNHNARepairSlice 19 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage19_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 19 slot = true := by
  by_cases h0 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage19Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage19Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage19Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage20Slice0_checked :
    checkDepthSixAHNHNARepairSlice 20 0 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage20Slice1_checked :
    checkDepthSixAHNHNARepairSlice 20 5 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage20Slice2_checked :
    checkDepthSixAHNHNARepairSlice 20 6 58 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage20_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 20 slot = true := by
  by_cases h0 : slot.val < 5
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage20Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 6
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage20Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage20Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage21Slice0_checked :
    checkDepthSixAHNHNARepairSlice 21 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage21_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 21 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage21Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage22Slice0_checked :
    checkDepthSixAHNHNARepairSlice 22 0 39 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage22Slice1_checked :
    checkDepthSixAHNHNARepairSlice 22 39 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage22Slice2_checked :
    checkDepthSixAHNHNARepairSlice 22 47 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage22Slice3_checked :
    checkDepthSixAHNHNARepairSlice 22 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage22_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 22 slot = true := by
  by_cases h0 : slot.val < 39
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage22Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage22Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage22Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage22Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage23Slice0_checked :
    checkDepthSixAHNHNARepairSlice 23 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage23_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 23 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage23Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch3_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 3 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage18_checked slot
  · exact depthSixAHNHNARepairPage19_checked slot
  · exact depthSixAHNHNARepairPage20_checked slot
  · exact depthSixAHNHNARepairPage21_checked slot
  · exact depthSixAHNHNARepairPage22_checked slot
  · exact depthSixAHNHNARepairPage23_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
