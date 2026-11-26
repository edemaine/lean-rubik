module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage468Slice0_checked :
    checkDepthSixAHNHNARepairSlice 468 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage468_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 468 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage468Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage469Slice0_checked :
    checkDepthSixAHNHNARepairSlice 469 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage469Slice1_checked :
    checkDepthSixAHNHNARepairSlice 469 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage469_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 469 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage469Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage469Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage470Slice0_checked :
    checkDepthSixAHNHNARepairSlice 470 0 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage470Slice1_checked :
    checkDepthSixAHNHNARepairSlice 470 4 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage470Slice2_checked :
    checkDepthSixAHNHNARepairSlice 470 5 59 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage470_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 470 slot = true := by
  by_cases h0 : slot.val < 4
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage470Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 5
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage470Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage470Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage471Slice0_checked :
    checkDepthSixAHNHNARepairSlice 471 0 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage471Slice1_checked :
    checkDepthSixAHNHNARepairSlice 471 17 47 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage471_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 471 slot = true := by
  by_cases h0 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage471Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage471Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage472Slice0_checked :
    checkDepthSixAHNHNARepairSlice 472 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage472_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 472 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage472Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage473Slice0_checked :
    checkDepthSixAHNHNARepairSlice 473 0 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage473Slice1_checked :
    checkDepthSixAHNHNARepairSlice 473 34 30 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage473_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 473 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage473Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage473Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch78_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 78 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage468_checked slot
  · exact depthSixAHNHNARepairPage469_checked slot
  · exact depthSixAHNHNARepairPage470_checked slot
  · exact depthSixAHNHNARepairPage471_checked slot
  · exact depthSixAHNHNARepairPage472_checked slot
  · exact depthSixAHNHNARepairPage473_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
