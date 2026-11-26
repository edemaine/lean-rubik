module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage72Slice0_checked :
    checkDepthSixAHNHNARepairSlice 72 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage72_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 72 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage72Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage73Slice0_checked :
    checkDepthSixAHNHNARepairSlice 73 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage73_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 73 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage73Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage74Slice0_checked :
    checkDepthSixAHNHNARepairSlice 74 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage74_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 74 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage74Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage75Slice0_checked :
    checkDepthSixAHNHNARepairSlice 75 0 24 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage75Slice1_checked :
    checkDepthSixAHNHNARepairSlice 75 24 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage75Slice2_checked :
    checkDepthSixAHNHNARepairSlice 75 25 39 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage75_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 75 slot = true := by
  by_cases h0 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage75Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage75Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage75Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage76Slice0_checked :
    checkDepthSixAHNHNARepairSlice 76 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage76_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 76 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage76Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage77Slice0_checked :
    checkDepthSixAHNHNARepairSlice 77 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage77_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 77 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage77Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch12_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 12 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage72_checked slot
  · exact depthSixAHNHNARepairPage73_checked slot
  · exact depthSixAHNHNARepairPage74_checked slot
  · exact depthSixAHNHNARepairPage75_checked slot
  · exact depthSixAHNHNARepairPage76_checked slot
  · exact depthSixAHNHNARepairPage77_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
