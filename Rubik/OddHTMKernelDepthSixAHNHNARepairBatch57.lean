module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage342Slice0_checked :
    checkDepthSixAHNHNARepairSlice 342 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage342_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 342 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage342Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage343Slice0_checked :
    checkDepthSixAHNHNARepairSlice 343 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage343Slice1_checked :
    checkDepthSixAHNHNARepairSlice 343 32 32 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage343_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 343 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage343Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage343Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage344Slice0_checked :
    checkDepthSixAHNHNARepairSlice 344 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage344_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 344 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage344Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage345Slice0_checked :
    checkDepthSixAHNHNARepairSlice 345 0 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage345Slice1_checked :
    checkDepthSixAHNHNARepairSlice 345 7 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage345Slice2_checked :
    checkDepthSixAHNHNARepairSlice 345 8 56 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage345_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 345 slot = true := by
  by_cases h0 : slot.val < 7
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage345Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 8
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage345Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage345Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage346Slice0_checked :
    checkDepthSixAHNHNARepairSlice 346 0 42 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage346Slice1_checked :
    checkDepthSixAHNHNARepairSlice 346 42 22 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage346_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 346 slot = true := by
  by_cases h0 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage346Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage346Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage347Slice0_checked :
    checkDepthSixAHNHNARepairSlice 347 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage347_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 347 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage347Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch57_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 57 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage342_checked slot
  · exact depthSixAHNHNARepairPage343_checked slot
  · exact depthSixAHNHNARepairPage344_checked slot
  · exact depthSixAHNHNARepairPage345_checked slot
  · exact depthSixAHNHNARepairPage346_checked slot
  · exact depthSixAHNHNARepairPage347_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
