module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage288Slice0_checked :
    checkDepthSixAHNHNARepairSlice 288 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage288Slice1_checked :
    checkDepthSixAHNHNARepairSlice 288 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage288_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 288 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage288Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage288Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage289Slice0_checked :
    checkDepthSixAHNHNARepairSlice 289 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage289_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 289 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage289Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage290Slice0_checked :
    checkDepthSixAHNHNARepairSlice 290 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage290_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 290 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage290Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage291Slice0_checked :
    checkDepthSixAHNHNARepairSlice 291 0 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage291Slice1_checked :
    checkDepthSixAHNHNARepairSlice 291 4 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage291Slice2_checked :
    checkDepthSixAHNHNARepairSlice 291 5 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage291Slice3_checked :
    checkDepthSixAHNHNARepairSlice 291 9 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage291Slice4_checked :
    checkDepthSixAHNHNARepairSlice 291 10 54 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage291_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 291 slot = true := by
  by_cases h0 : slot.val < 4
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage291Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 5
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage291Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 9
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage291Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 10
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage291Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage291Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage292Slice0_checked :
    checkDepthSixAHNHNARepairSlice 292 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage292_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 292 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage292Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage293Slice0_checked :
    checkDepthSixAHNHNARepairSlice 293 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage293_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 293 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage293Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch48_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 48 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage288_checked slot
  · exact depthSixAHNHNARepairPage289_checked slot
  · exact depthSixAHNHNARepairPage290_checked slot
  · exact depthSixAHNHNARepairPage291_checked slot
  · exact depthSixAHNHNARepairPage292_checked slot
  · exact depthSixAHNHNARepairPage293_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
