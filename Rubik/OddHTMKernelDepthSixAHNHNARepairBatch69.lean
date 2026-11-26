module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage414Slice0_checked :
    checkDepthSixAHNHNARepairSlice 414 0 2 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage414Slice1_checked :
    checkDepthSixAHNHNARepairSlice 414 2 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage414Slice2_checked :
    checkDepthSixAHNHNARepairSlice 414 3 21 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage414Slice3_checked :
    checkDepthSixAHNHNARepairSlice 414 24 40 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage414_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 414 slot = true := by
  by_cases h0 : slot.val < 2
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage414Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 3
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage414Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage414Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage414Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage415Slice0_checked :
    checkDepthSixAHNHNARepairSlice 415 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage415_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 415 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage415Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage416Slice0_checked :
    checkDepthSixAHNHNARepairSlice 416 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage416_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 416 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage416Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage417Slice0_checked :
    checkDepthSixAHNHNARepairSlice 417 0 13 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage417Slice1_checked :
    checkDepthSixAHNHNARepairSlice 417 13 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage417Slice2_checked :
    checkDepthSixAHNHNARepairSlice 417 14 50 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage417_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 417 slot = true := by
  by_cases h0 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage417Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 14
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage417Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage417Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage418Slice0_checked :
    checkDepthSixAHNHNARepairSlice 418 0 27 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage418Slice1_checked :
    checkDepthSixAHNHNARepairSlice 418 27 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage418Slice2_checked :
    checkDepthSixAHNHNARepairSlice 418 28 36 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage418_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 418 slot = true := by
  by_cases h0 : slot.val < 27
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage418Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 28
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage418Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage418Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage419Slice0_checked :
    checkDepthSixAHNHNARepairSlice 419 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage419_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 419 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage419Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch69_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 69 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage414_checked slot
  · exact depthSixAHNHNARepairPage415_checked slot
  · exact depthSixAHNHNARepairPage416_checked slot
  · exact depthSixAHNHNARepairPage417_checked slot
  · exact depthSixAHNHNARepairPage418_checked slot
  · exact depthSixAHNHNARepairPage419_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
