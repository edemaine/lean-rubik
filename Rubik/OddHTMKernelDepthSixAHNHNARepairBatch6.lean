module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage36Slice0_checked :
    checkDepthSixAHNHNARepairSlice 36 0 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage36Slice1_checked :
    checkDepthSixAHNHNARepairSlice 36 5 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage36Slice2_checked :
    checkDepthSixAHNHNARepairSlice 36 6 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage36Slice3_checked :
    checkDepthSixAHNHNARepairSlice 36 13 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage36Slice4_checked :
    checkDepthSixAHNHNARepairSlice 36 14 50 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage36_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 36 slot = true := by
  by_cases h0 : slot.val < 5
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage36Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 6
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage36Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage36Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 14
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage36Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage36Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage37Slice0_checked :
    checkDepthSixAHNHNARepairSlice 37 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage37_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 37 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage37Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage38Slice0_checked :
    checkDepthSixAHNHNARepairSlice 38 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage38Slice1_checked :
    checkDepthSixAHNHNARepairSlice 38 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage38_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 38 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage38Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage38Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage39Slice0_checked :
    checkDepthSixAHNHNARepairSlice 39 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage39_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 39 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage39Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage40Slice0_checked :
    checkDepthSixAHNHNARepairSlice 40 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage40_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 40 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage40Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage41Slice0_checked :
    checkDepthSixAHNHNARepairSlice 41 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage41_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 41 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage41Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch6_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 6 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage36_checked slot
  · exact depthSixAHNHNARepairPage37_checked slot
  · exact depthSixAHNHNARepairPage38_checked slot
  · exact depthSixAHNHNARepairPage39_checked slot
  · exact depthSixAHNHNARepairPage40_checked slot
  · exact depthSixAHNHNARepairPage41_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
