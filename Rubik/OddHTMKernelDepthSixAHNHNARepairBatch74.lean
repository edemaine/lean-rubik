module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage444Slice0_checked :
    checkDepthSixAHNHNARepairSlice 444 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage444_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 444 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage444Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage445Slice0_checked :
    checkDepthSixAHNHNARepairSlice 445 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage445_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 445 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage445Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage446Slice0_checked :
    checkDepthSixAHNHNARepairSlice 446 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage446_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 446 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage446Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage447Slice0_checked :
    checkDepthSixAHNHNARepairSlice 447 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage447_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 447 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage447Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage448Slice0_checked :
    checkDepthSixAHNHNARepairSlice 448 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage448_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 448 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage448Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage449Slice0_checked :
    checkDepthSixAHNHNARepairSlice 449 0 52 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage449Slice1_checked :
    checkDepthSixAHNHNARepairSlice 449 52 12 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage449_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 449 slot = true := by
  by_cases h0 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage449Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage449Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch74_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 74 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage444_checked slot
  · exact depthSixAHNHNARepairPage445_checked slot
  · exact depthSixAHNHNARepairPage446_checked slot
  · exact depthSixAHNHNARepairPage447_checked slot
  · exact depthSixAHNHNARepairPage448_checked slot
  · exact depthSixAHNHNARepairPage449_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
