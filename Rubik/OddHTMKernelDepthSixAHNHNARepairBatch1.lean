module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage6Slice0_checked :
    checkDepthSixAHNHNARepairSlice 6 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage6_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 6 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage6Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage7Slice0_checked :
    checkDepthSixAHNHNARepairSlice 7 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage7_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 7 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage7Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage8Slice0_checked :
    checkDepthSixAHNHNARepairSlice 8 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage8_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 8 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage8Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage9Slice0_checked :
    checkDepthSixAHNHNARepairSlice 9 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage9_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 9 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage9Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage10Slice0_checked :
    checkDepthSixAHNHNARepairSlice 10 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage10_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 10 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage10Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage11Slice0_checked :
    checkDepthSixAHNHNARepairSlice 11 0 25 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage11Slice1_checked :
    checkDepthSixAHNHNARepairSlice 11 25 39 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage11_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 11 slot = true := by
  by_cases h0 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage11Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage11Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch1_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 1 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage6_checked slot
  · exact depthSixAHNHNARepairPage7_checked slot
  · exact depthSixAHNHNARepairPage8_checked slot
  · exact depthSixAHNHNARepairPage9_checked slot
  · exact depthSixAHNHNARepairPage10_checked slot
  · exact depthSixAHNHNARepairPage11_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
