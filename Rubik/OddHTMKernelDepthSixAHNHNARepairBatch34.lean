module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage204Slice0_checked :
    checkDepthSixAHNHNARepairSlice 204 0 20 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage204Slice1_checked :
    checkDepthSixAHNHNARepairSlice 204 20 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage204Slice2_checked :
    checkDepthSixAHNHNARepairSlice 204 21 43 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage204_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 204 slot = true := by
  by_cases h0 : slot.val < 20
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage204Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage204Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage204Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage205Slice0_checked :
    checkDepthSixAHNHNARepairSlice 205 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage205_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 205 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage205Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage206Slice0_checked :
    checkDepthSixAHNHNARepairSlice 206 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage206_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 206 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage206Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage207Slice0_checked :
    checkDepthSixAHNHNARepairSlice 207 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage207_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 207 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage207Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage208Slice0_checked :
    checkDepthSixAHNHNARepairSlice 208 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage208Slice1_checked :
    checkDepthSixAHNHNARepairSlice 208 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage208_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 208 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage208Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage208Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage209Slice0_checked :
    checkDepthSixAHNHNARepairSlice 209 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage209_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 209 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage209Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch34_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 34 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage204_checked slot
  · exact depthSixAHNHNARepairPage205_checked slot
  · exact depthSixAHNHNARepairPage206_checked slot
  · exact depthSixAHNHNARepairPage207_checked slot
  · exact depthSixAHNHNARepairPage208_checked slot
  · exact depthSixAHNHNARepairPage209_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
