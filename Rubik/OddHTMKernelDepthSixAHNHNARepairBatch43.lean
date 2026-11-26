module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage258Slice0_checked :
    checkDepthSixAHNHNARepairSlice 258 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage258_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 258 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage258Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage259Slice0_checked :
    checkDepthSixAHNHNARepairSlice 259 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage259_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 259 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage259Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage260Slice0_checked :
    checkDepthSixAHNHNARepairSlice 260 0 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice1_checked :
    checkDepthSixAHNHNARepairSlice 260 19 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice2_checked :
    checkDepthSixAHNHNARepairSlice 260 33 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice3_checked :
    checkDepthSixAHNHNARepairSlice 260 47 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice4_checked :
    checkDepthSixAHNHNARepairSlice 260 51 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice5_checked :
    checkDepthSixAHNHNARepairSlice 260 55 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage260Slice6_checked :
    checkDepthSixAHNHNARepairSlice 260 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage260_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 260 slot = true := by
  by_cases h0 : slot.val < 19
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice4_checked slot (by omega) (by omega)
  by_cases h5 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice5_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage260Slice6_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage261Slice0_checked :
    checkDepthSixAHNHNARepairSlice 261 0 21 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage261Slice1_checked :
    checkDepthSixAHNHNARepairSlice 261 21 43 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage261_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 261 slot = true := by
  by_cases h0 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage261Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage261Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage262Slice0_checked :
    checkDepthSixAHNHNARepairSlice 262 0 42 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage262Slice1_checked :
    checkDepthSixAHNHNARepairSlice 262 42 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage262Slice2_checked :
    checkDepthSixAHNHNARepairSlice 262 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage262_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 262 slot = true := by
  by_cases h0 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage262Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage262Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage262Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage263Slice0_checked :
    checkDepthSixAHNHNARepairSlice 263 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage263_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 263 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage263Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch43_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 43 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage258_checked slot
  · exact depthSixAHNHNARepairPage259_checked slot
  · exact depthSixAHNHNARepairPage260_checked slot
  · exact depthSixAHNHNARepairPage261_checked slot
  · exact depthSixAHNHNARepairPage262_checked slot
  · exact depthSixAHNHNARepairPage263_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
