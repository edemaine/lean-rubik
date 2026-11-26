module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage300Slice0_checked :
    checkDepthSixAHNHNARepairSlice 300 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage300_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 300 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage300Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage301Slice0_checked :
    checkDepthSixAHNHNARepairSlice 301 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage301_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 301 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage301Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage302Slice0_checked :
    checkDepthSixAHNHNARepairSlice 302 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage302_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 302 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage302Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage303Slice0_checked :
    checkDepthSixAHNHNARepairSlice 303 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage303_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 303 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage303Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage304Slice0_checked :
    checkDepthSixAHNHNARepairSlice 304 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage304_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 304 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage304Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage305Slice0_checked :
    checkDepthSixAHNHNARepairSlice 305 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage305_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 305 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage305Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch50_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 50 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage300_checked slot
  · exact depthSixAHNHNARepairPage301_checked slot
  · exact depthSixAHNHNARepairPage302_checked slot
  · exact depthSixAHNHNARepairPage303_checked slot
  · exact depthSixAHNHNARepairPage304_checked slot
  · exact depthSixAHNHNARepairPage305_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
