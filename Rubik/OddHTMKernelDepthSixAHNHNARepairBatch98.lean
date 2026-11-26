module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage588Slice0_checked :
    checkDepthSixAHNHNARepairSlice 588 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage588_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 588 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage588Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage589Slice0_checked :
    checkDepthSixAHNHNARepairSlice 589 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage589_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 589 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage589Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage590Slice0_checked :
    checkDepthSixAHNHNARepairSlice 590 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage590_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 590 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage590Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage591Slice0_checked :
    checkDepthSixAHNHNARepairSlice 591 0 58 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage591Slice1_checked :
    checkDepthSixAHNHNARepairSlice 591 58 2 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage591Slice2_checked :
    checkDepthSixAHNHNARepairSlice 591 60 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage591_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 591 slot = true := by
  by_cases h0 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage591Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage591Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage591Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage592Slice0_checked :
    checkDepthSixAHNHNARepairSlice 592 0 44 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage592Slice1_checked :
    checkDepthSixAHNHNARepairSlice 592 44 20 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage592_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 592 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage592Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage592Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage593Slice0_checked :
    checkDepthSixAHNHNARepairSlice 593 0 9 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage593Slice1_checked :
    checkDepthSixAHNHNARepairSlice 593 9 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage593Slice2_checked :
    checkDepthSixAHNHNARepairSlice 593 10 54 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage593_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 593 slot = true := by
  by_cases h0 : slot.val < 9
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage593Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 10
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage593Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage593Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch98_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 98 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage588_checked slot
  · exact depthSixAHNHNARepairPage589_checked slot
  · exact depthSixAHNHNARepairPage590_checked slot
  · exact depthSixAHNHNARepairPage591_checked slot
  · exact depthSixAHNHNARepairPage592_checked slot
  · exact depthSixAHNHNARepairPage593_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
