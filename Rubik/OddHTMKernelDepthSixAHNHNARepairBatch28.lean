module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage168Slice0_checked :
    checkDepthSixAHNHNARepairSlice 168 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage168_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 168 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage168Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage169Slice0_checked :
    checkDepthSixAHNHNARepairSlice 169 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage169_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 169 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage169Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage170Slice0_checked :
    checkDepthSixAHNHNARepairSlice 170 0 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice1_checked :
    checkDepthSixAHNHNARepairSlice 170 1 13 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice2_checked :
    checkDepthSixAHNHNARepairSlice 170 14 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice3_checked :
    checkDepthSixAHNHNARepairSlice 170 15 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice4_checked :
    checkDepthSixAHNHNARepairSlice 170 49 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice5_checked :
    checkDepthSixAHNHNARepairSlice 170 56 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage170Slice6_checked :
    checkDepthSixAHNHNARepairSlice 170 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage170_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 170 slot = true := by
  by_cases h0 : slot.val < 1
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 14
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 15
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice4_checked slot (by omega) (by omega)
  by_cases h5 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice5_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage170Slice6_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage171Slice0_checked :
    checkDepthSixAHNHNARepairSlice 171 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage171_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 171 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage171Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage172Slice0_checked :
    checkDepthSixAHNHNARepairSlice 172 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage172_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 172 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage172Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage173Slice0_checked :
    checkDepthSixAHNHNARepairSlice 173 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage173_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 173 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage173Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch28_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 28 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage168_checked slot
  · exact depthSixAHNHNARepairPage169_checked slot
  · exact depthSixAHNHNARepairPage170_checked slot
  · exact depthSixAHNHNARepairPage171_checked slot
  · exact depthSixAHNHNARepairPage172_checked slot
  · exact depthSixAHNHNARepairPage173_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
