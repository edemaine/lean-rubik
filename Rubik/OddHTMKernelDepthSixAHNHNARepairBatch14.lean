module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage84Slice0_checked :
    checkDepthSixAHNHNARepairSlice 84 0 62 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage84Slice1_checked :
    checkDepthSixAHNHNARepairSlice 84 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage84_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 84 slot = true := by
  by_cases h0 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage84Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage84Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage85Slice0_checked :
    checkDepthSixAHNHNARepairSlice 85 0 42 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage85Slice1_checked :
    checkDepthSixAHNHNARepairSlice 85 42 22 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage85_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 85 slot = true := by
  by_cases h0 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage85Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage85Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage86Slice0_checked :
    checkDepthSixAHNHNARepairSlice 86 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage86_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 86 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage86Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage87Slice0_checked :
    checkDepthSixAHNHNARepairSlice 87 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage87_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 87 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage87Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage88Slice0_checked :
    checkDepthSixAHNHNARepairSlice 88 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage88Slice1_checked :
    checkDepthSixAHNHNARepairSlice 88 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage88_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 88 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage88Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage88Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage89Slice0_checked :
    checkDepthSixAHNHNARepairSlice 89 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage89_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 89 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage89Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch14_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 14 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage84_checked slot
  · exact depthSixAHNHNARepairPage85_checked slot
  · exact depthSixAHNHNARepairPage86_checked slot
  · exact depthSixAHNHNARepairPage87_checked slot
  · exact depthSixAHNHNARepairPage88_checked slot
  · exact depthSixAHNHNARepairPage89_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
