module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage102Slice0_checked :
    checkDepthSixAHNHNARepairSlice 102 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage102Slice1_checked :
    checkDepthSixAHNHNARepairSlice 102 53 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage102Slice2_checked :
    checkDepthSixAHNHNARepairSlice 102 61 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage102Slice3_checked :
    checkDepthSixAHNHNARepairSlice 102 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage102_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 102 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage102Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage102Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage102Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage102Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage103Slice0_checked :
    checkDepthSixAHNHNARepairSlice 103 0 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage103Slice1_checked :
    checkDepthSixAHNHNARepairSlice 103 15 2 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage103Slice2_checked :
    checkDepthSixAHNHNARepairSlice 103 17 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage103Slice3_checked :
    checkDepthSixAHNHNARepairSlice 103 20 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage103Slice4_checked :
    checkDepthSixAHNHNARepairSlice 103 21 10 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage103Slice5_checked :
    checkDepthSixAHNHNARepairSlice 103 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage103_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 103 slot = true := by
  by_cases h0 : slot.val < 15
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 20
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage103Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage104Slice0_checked :
    checkDepthSixAHNHNARepairSlice 104 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage104_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 104 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage104Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage105Slice0_checked :
    checkDepthSixAHNHNARepairSlice 105 0 13 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage105Slice1_checked :
    checkDepthSixAHNHNARepairSlice 105 13 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage105Slice2_checked :
    checkDepthSixAHNHNARepairSlice 105 14 50 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage105_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 105 slot = true := by
  by_cases h0 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage105Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 14
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage105Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage105Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage106Slice0_checked :
    checkDepthSixAHNHNARepairSlice 106 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage106_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 106 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage106Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage107Slice0_checked :
    checkDepthSixAHNHNARepairSlice 107 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage107_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 107 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage107Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch17_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 17 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage102_checked slot
  · exact depthSixAHNHNARepairPage103_checked slot
  · exact depthSixAHNHNARepairPage104_checked slot
  · exact depthSixAHNHNARepairPage105_checked slot
  · exact depthSixAHNHNARepairPage106_checked slot
  · exact depthSixAHNHNARepairPage107_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
