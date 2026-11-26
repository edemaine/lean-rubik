module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage474Slice0_checked :
    checkDepthSixAHNHNARepairSlice 474 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage474_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 474 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage474Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage475Slice0_checked :
    checkDepthSixAHNHNARepairSlice 475 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage475_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 475 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage475Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage476Slice0_checked :
    checkDepthSixAHNHNARepairSlice 476 0 51 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage476Slice1_checked :
    checkDepthSixAHNHNARepairSlice 476 51 13 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage476_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 476 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage476Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage476Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage477Slice0_checked :
    checkDepthSixAHNHNARepairSlice 477 0 33 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage477Slice1_checked :
    checkDepthSixAHNHNARepairSlice 477 33 31 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage477_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 477 slot = true := by
  by_cases h0 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage477Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage477Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage478Slice0_checked :
    checkDepthSixAHNHNARepairSlice 478 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage478Slice1_checked :
    checkDepthSixAHNHNARepairSlice 478 31 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage478Slice2_checked :
    checkDepthSixAHNHNARepairSlice 478 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage478_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 478 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage478Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage478Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage478Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage479Slice0_checked :
    checkDepthSixAHNHNARepairSlice 479 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage479_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 479 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage479Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch79_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 79 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage474_checked slot
  · exact depthSixAHNHNARepairPage475_checked slot
  · exact depthSixAHNHNARepairPage476_checked slot
  · exact depthSixAHNHNARepairPage477_checked slot
  · exact depthSixAHNHNARepairPage478_checked slot
  · exact depthSixAHNHNARepairPage479_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
