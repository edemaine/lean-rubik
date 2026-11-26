module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage270Slice0_checked :
    checkDepthSixAHNHNARepairSlice 270 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage270_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 270 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage270Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage271Slice0_checked :
    checkDepthSixAHNHNARepairSlice 271 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage271Slice1_checked :
    checkDepthSixAHNHNARepairSlice 271 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage271_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 271 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage271Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage271Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage272Slice0_checked :
    checkDepthSixAHNHNARepairSlice 272 0 47 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage272Slice1_checked :
    checkDepthSixAHNHNARepairSlice 272 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage272_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 272 slot = true := by
  by_cases h0 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage272Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage272Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage273Slice0_checked :
    checkDepthSixAHNHNARepairSlice 273 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage273_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 273 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage273Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage274Slice0_checked :
    checkDepthSixAHNHNARepairSlice 274 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage274_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 274 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage274Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage275Slice0_checked :
    checkDepthSixAHNHNARepairSlice 275 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage275_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 275 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage275Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch45_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 45 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage270_checked slot
  · exact depthSixAHNHNARepairPage271_checked slot
  · exact depthSixAHNHNARepairPage272_checked slot
  · exact depthSixAHNHNARepairPage273_checked slot
  · exact depthSixAHNHNARepairPage274_checked slot
  · exact depthSixAHNHNARepairPage275_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
