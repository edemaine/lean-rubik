module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage282Slice0_checked :
    checkDepthSixAHNHNARepairSlice 282 0 10 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage282Slice1_checked :
    checkDepthSixAHNHNARepairSlice 282 10 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage282Slice2_checked :
    checkDepthSixAHNHNARepairSlice 282 11 46 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage282Slice3_checked :
    checkDepthSixAHNHNARepairSlice 282 57 7 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage282_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 282 slot = true := by
  by_cases h0 : slot.val < 10
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage282Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 11
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage282Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage282Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage282Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage283Slice0_checked :
    checkDepthSixAHNHNARepairSlice 283 0 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage283Slice1_checked :
    checkDepthSixAHNHNARepairSlice 283 16 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage283Slice2_checked :
    checkDepthSixAHNHNARepairSlice 283 17 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage283Slice3_checked :
    checkDepthSixAHNHNARepairSlice 283 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage283_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 283 slot = true := by
  by_cases h0 : slot.val < 16
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage283Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage283Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage283Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage283Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage284Slice0_checked :
    checkDepthSixAHNHNARepairSlice 284 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage284_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 284 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage284Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage285Slice0_checked :
    checkDepthSixAHNHNARepairSlice 285 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage285_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 285 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage285Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage286Slice0_checked :
    checkDepthSixAHNHNARepairSlice 286 0 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage286Slice1_checked :
    checkDepthSixAHNHNARepairSlice 286 34 30 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage286_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 286 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage286Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage286Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage287Slice0_checked :
    checkDepthSixAHNHNARepairSlice 287 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage287_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 287 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage287Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch47_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 47 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage282_checked slot
  · exact depthSixAHNHNARepairPage283_checked slot
  · exact depthSixAHNHNARepairPage284_checked slot
  · exact depthSixAHNHNARepairPage285_checked slot
  · exact depthSixAHNHNARepairPage286_checked slot
  · exact depthSixAHNHNARepairPage287_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
