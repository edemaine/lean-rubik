module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage324Slice0_checked :
    checkDepthSixAHNHNARepairSlice 324 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage324_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 324 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage324Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage325Slice0_checked :
    checkDepthSixAHNHNARepairSlice 325 0 24 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage325Slice1_checked :
    checkDepthSixAHNHNARepairSlice 325 24 11 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage325Slice2_checked :
    checkDepthSixAHNHNARepairSlice 325 35 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage325Slice3_checked :
    checkDepthSixAHNHNARepairSlice 325 42 22 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage325_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 325 slot = true := by
  by_cases h0 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage325Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage325Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage325Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage325Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage326Slice0_checked :
    checkDepthSixAHNHNARepairSlice 326 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage326_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 326 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage326Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage327Slice0_checked :
    checkDepthSixAHNHNARepairSlice 327 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage327_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 327 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage327Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage328Slice0_checked :
    checkDepthSixAHNHNARepairSlice 328 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage328_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 328 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage328Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage329Slice0_checked :
    checkDepthSixAHNHNARepairSlice 329 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage329_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 329 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage329Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch54_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 54 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage324_checked slot
  · exact depthSixAHNHNARepairPage325_checked slot
  · exact depthSixAHNHNARepairPage326_checked slot
  · exact depthSixAHNHNARepairPage327_checked slot
  · exact depthSixAHNHNARepairPage328_checked slot
  · exact depthSixAHNHNARepairPage329_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
