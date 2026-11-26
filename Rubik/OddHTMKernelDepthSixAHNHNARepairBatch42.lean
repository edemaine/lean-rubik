module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage252Slice0_checked :
    checkDepthSixAHNHNARepairSlice 252 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage252_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 252 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage252Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage253Slice0_checked :
    checkDepthSixAHNHNARepairSlice 253 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage253_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 253 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage253Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage254Slice0_checked :
    checkDepthSixAHNHNARepairSlice 254 0 33 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage254Slice1_checked :
    checkDepthSixAHNHNARepairSlice 254 33 31 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage254_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 254 slot = true := by
  by_cases h0 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage254Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage254Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage255Slice0_checked :
    checkDepthSixAHNHNARepairSlice 255 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage255_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 255 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage255Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage256Slice0_checked :
    checkDepthSixAHNHNARepairSlice 256 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage256_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 256 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage256Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage257Slice0_checked :
    checkDepthSixAHNHNARepairSlice 257 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage257Slice1_checked :
    checkDepthSixAHNHNARepairSlice 257 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage257_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 257 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage257Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage257Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch42_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 42 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage252_checked slot
  · exact depthSixAHNHNARepairPage253_checked slot
  · exact depthSixAHNHNARepairPage254_checked slot
  · exact depthSixAHNHNARepairPage255_checked slot
  · exact depthSixAHNHNARepairPage256_checked slot
  · exact depthSixAHNHNARepairPage257_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
