module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage132Slice0_checked :
    checkDepthSixAHNHNARepairSlice 132 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage132_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 132 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage132Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage133Slice0_checked :
    checkDepthSixAHNHNARepairSlice 133 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage133_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 133 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage133Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage134Slice0_checked :
    checkDepthSixAHNHNARepairSlice 134 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage134_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 134 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage134Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage135Slice0_checked :
    checkDepthSixAHNHNARepairSlice 135 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage135_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 135 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage135Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage136Slice0_checked :
    checkDepthSixAHNHNARepairSlice 136 0 21 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage136Slice1_checked :
    checkDepthSixAHNHNARepairSlice 136 21 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage136Slice2_checked :
    checkDepthSixAHNHNARepairSlice 136 22 42 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage136_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 136 slot = true := by
  by_cases h0 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage136Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 22
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage136Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage136Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage137Slice0_checked :
    checkDepthSixAHNHNARepairSlice 137 0 20 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage137Slice1_checked :
    checkDepthSixAHNHNARepairSlice 137 20 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage137Slice2_checked :
    checkDepthSixAHNHNARepairSlice 137 25 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage137Slice3_checked :
    checkDepthSixAHNHNARepairSlice 137 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage137_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 137 slot = true := by
  by_cases h0 : slot.val < 20
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage137Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage137Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage137Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage137Slice3_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch22_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 22 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage132_checked slot
  · exact depthSixAHNHNARepairPage133_checked slot
  · exact depthSixAHNHNARepairPage134_checked slot
  · exact depthSixAHNHNARepairPage135_checked slot
  · exact depthSixAHNHNARepairPage136_checked slot
  · exact depthSixAHNHNARepairPage137_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
