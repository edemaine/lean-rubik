module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage306Slice0_checked :
    checkDepthSixAHNHNARepairSlice 306 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage306_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 306 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage306Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage307Slice0_checked :
    checkDepthSixAHNHNARepairSlice 307 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage307Slice1_checked :
    checkDepthSixAHNHNARepairSlice 307 32 20 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage307Slice2_checked :
    checkDepthSixAHNHNARepairSlice 307 52 12 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage307_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 307 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage307Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage307Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage307Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage308Slice0_checked :
    checkDepthSixAHNHNARepairSlice 308 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage308_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 308 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage308Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage309Slice0_checked :
    checkDepthSixAHNHNARepairSlice 309 0 50 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage309Slice1_checked :
    checkDepthSixAHNHNARepairSlice 309 50 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage309Slice2_checked :
    checkDepthSixAHNHNARepairSlice 309 51 13 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage309_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 309 slot = true := by
  by_cases h0 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage309Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage309Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage309Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage310Slice0_checked :
    checkDepthSixAHNHNARepairSlice 310 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage310Slice1_checked :
    checkDepthSixAHNHNARepairSlice 310 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage310_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 310 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage310Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage310Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage311Slice0_checked :
    checkDepthSixAHNHNARepairSlice 311 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage311_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 311 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage311Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch51_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 51 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage306_checked slot
  · exact depthSixAHNHNARepairPage307_checked slot
  · exact depthSixAHNHNARepairPage308_checked slot
  · exact depthSixAHNHNARepairPage309_checked slot
  · exact depthSixAHNHNARepairPage310_checked slot
  · exact depthSixAHNHNARepairPage311_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
