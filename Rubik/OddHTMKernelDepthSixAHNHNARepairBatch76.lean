module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage456Slice0_checked :
    checkDepthSixAHNHNARepairSlice 456 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage456_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 456 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage456Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage457Slice0_checked :
    checkDepthSixAHNHNARepairSlice 457 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage457_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 457 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage457Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage458Slice0_checked :
    checkDepthSixAHNHNARepairSlice 458 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage458_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 458 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage458Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage459Slice0_checked :
    checkDepthSixAHNHNARepairSlice 459 0 51 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage459Slice1_checked :
    checkDepthSixAHNHNARepairSlice 459 51 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage459Slice2_checked :
    checkDepthSixAHNHNARepairSlice 459 52 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage459Slice3_checked :
    checkDepthSixAHNHNARepairSlice 459 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage459_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 459 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage459Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage459Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage459Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage459Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage460Slice0_checked :
    checkDepthSixAHNHNARepairSlice 460 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage460_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 460 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage460Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage461Slice0_checked :
    checkDepthSixAHNHNARepairSlice 461 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage461_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 461 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage461Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch76_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 76 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage456_checked slot
  · exact depthSixAHNHNARepairPage457_checked slot
  · exact depthSixAHNHNARepairPage458_checked slot
  · exact depthSixAHNHNARepairPage459_checked slot
  · exact depthSixAHNHNARepairPage460_checked slot
  · exact depthSixAHNHNARepairPage461_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
