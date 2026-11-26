module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage498Slice0_checked :
    checkDepthSixAHNHNARepairSlice 498 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage498Slice1_checked :
    checkDepthSixAHNHNARepairSlice 498 55 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage498Slice2_checked :
    checkDepthSixAHNHNARepairSlice 498 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage498_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 498 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage498Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage498Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage498Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage499Slice0_checked :
    checkDepthSixAHNHNARepairSlice 499 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage499_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 499 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage499Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage500Slice0_checked :
    checkDepthSixAHNHNARepairSlice 500 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage500_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 500 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage500Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage501Slice0_checked :
    checkDepthSixAHNHNARepairSlice 501 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage501_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 501 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage501Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage502Slice0_checked :
    checkDepthSixAHNHNARepairSlice 502 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage502_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 502 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage502Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage503Slice0_checked :
    checkDepthSixAHNHNARepairSlice 503 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage503_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 503 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage503Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch83_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 83 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage498_checked slot
  · exact depthSixAHNHNARepairPage499_checked slot
  · exact depthSixAHNHNARepairPage500_checked slot
  · exact depthSixAHNHNARepairPage501_checked slot
  · exact depthSixAHNHNARepairPage502_checked slot
  · exact depthSixAHNHNARepairPage503_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
