module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage408Slice0_checked :
    checkDepthSixAHNHNARepairSlice 408 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage408_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 408 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage408Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage409Slice0_checked :
    checkDepthSixAHNHNARepairSlice 409 0 25 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage409Slice1_checked :
    checkDepthSixAHNHNARepairSlice 409 25 25 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage409Slice2_checked :
    checkDepthSixAHNHNARepairSlice 409 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage409_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 409 slot = true := by
  by_cases h0 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage409Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage409Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage409Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage410Slice0_checked :
    checkDepthSixAHNHNARepairSlice 410 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage410_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 410 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage410Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage411Slice0_checked :
    checkDepthSixAHNHNARepairSlice 411 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage411_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 411 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage411Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage412Slice0_checked :
    checkDepthSixAHNHNARepairSlice 412 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage412_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 412 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage412Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage413Slice0_checked :
    checkDepthSixAHNHNARepairSlice 413 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage413_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 413 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage413Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch68_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 68 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage408_checked slot
  · exact depthSixAHNHNARepairPage409_checked slot
  · exact depthSixAHNHNARepairPage410_checked slot
  · exact depthSixAHNHNARepairPage411_checked slot
  · exact depthSixAHNHNARepairPage412_checked slot
  · exact depthSixAHNHNARepairPage413_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
