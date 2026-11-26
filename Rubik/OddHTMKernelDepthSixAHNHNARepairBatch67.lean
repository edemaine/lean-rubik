module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage402Slice0_checked :
    checkDepthSixAHNHNARepairSlice 402 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage402_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 402 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage402Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage403Slice0_checked :
    checkDepthSixAHNHNARepairSlice 403 0 56 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage403Slice1_checked :
    checkDepthSixAHNHNARepairSlice 403 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage403_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 403 slot = true := by
  by_cases h0 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage403Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage403Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage404Slice0_checked :
    checkDepthSixAHNHNARepairSlice 404 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage404_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 404 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage404Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage405Slice0_checked :
    checkDepthSixAHNHNARepairSlice 405 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage405_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 405 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage405Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage406Slice0_checked :
    checkDepthSixAHNHNARepairSlice 406 0 28 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage406Slice1_checked :
    checkDepthSixAHNHNARepairSlice 406 28 36 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage406_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 406 slot = true := by
  by_cases h0 : slot.val < 28
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage406Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage406Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage407Slice0_checked :
    checkDepthSixAHNHNARepairSlice 407 0 57 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage407Slice1_checked :
    checkDepthSixAHNHNARepairSlice 407 57 7 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage407_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 407 slot = true := by
  by_cases h0 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage407Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage407Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch67_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 67 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage402_checked slot
  · exact depthSixAHNHNARepairPage403_checked slot
  · exact depthSixAHNHNARepairPage404_checked slot
  · exact depthSixAHNHNARepairPage405_checked slot
  · exact depthSixAHNHNARepairPage406_checked slot
  · exact depthSixAHNHNARepairPage407_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
