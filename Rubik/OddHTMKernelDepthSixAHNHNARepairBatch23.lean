module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage138Slice0_checked :
    checkDepthSixAHNHNARepairSlice 138 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage138_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 138 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage138Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage139Slice0_checked :
    checkDepthSixAHNHNARepairSlice 139 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage139_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 139 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage139Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage140Slice0_checked :
    checkDepthSixAHNHNARepairSlice 140 0 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage140Slice1_checked :
    checkDepthSixAHNHNARepairSlice 140 34 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage140Slice2_checked :
    checkDepthSixAHNHNARepairSlice 140 35 29 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage140_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 140 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage140Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage140Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage140Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage141Slice0_checked :
    checkDepthSixAHNHNARepairSlice 141 0 63 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage141Slice1_checked :
    checkDepthSixAHNHNARepairSlice 141 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage141_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 141 slot = true := by
  by_cases h0 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage141Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage141Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage142Slice0_checked :
    checkDepthSixAHNHNARepairSlice 142 0 56 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage142Slice1_checked :
    checkDepthSixAHNHNARepairSlice 142 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage142_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 142 slot = true := by
  by_cases h0 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage142Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage142Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage143Slice0_checked :
    checkDepthSixAHNHNARepairSlice 143 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage143_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 143 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage143Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch23_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 23 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage138_checked slot
  · exact depthSixAHNHNARepairPage139_checked slot
  · exact depthSixAHNHNARepairPage140_checked slot
  · exact depthSixAHNHNARepairPage141_checked slot
  · exact depthSixAHNHNARepairPage142_checked slot
  · exact depthSixAHNHNARepairPage143_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
