module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage606Slice0_checked :
    checkDepthSixAHNHNARepairSlice 606 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage606_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 606 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage606Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage607Slice0_checked :
    checkDepthSixAHNHNARepairSlice 607 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage607_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 607 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage607Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage608Slice0_checked :
    checkDepthSixAHNHNARepairSlice 608 0 26 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage608Slice1_checked :
    checkDepthSixAHNHNARepairSlice 608 26 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage608Slice2_checked :
    checkDepthSixAHNHNARepairSlice 608 27 37 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage608_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 608 slot = true := by
  by_cases h0 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage608Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 27
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage608Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage608Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage609Slice0_checked :
    checkDepthSixAHNHNARepairSlice 609 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage609_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 609 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage609Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage610Slice0_checked :
    checkDepthSixAHNHNARepairSlice 610 0 58 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage610Slice1_checked :
    checkDepthSixAHNHNARepairSlice 610 58 6 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage610_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 610 slot = true := by
  by_cases h0 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage610Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage610Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage611Slice0_checked :
    checkDepthSixAHNHNARepairSlice 611 0 30 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage611Slice1_checked :
    checkDepthSixAHNHNARepairSlice 611 30 34 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage611_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 611 slot = true := by
  by_cases h0 : slot.val < 30
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage611Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage611Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch101_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 101 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage606_checked slot
  · exact depthSixAHNHNARepairPage607_checked slot
  · exact depthSixAHNHNARepairPage608_checked slot
  · exact depthSixAHNHNARepairPage609_checked slot
  · exact depthSixAHNHNARepairPage610_checked slot
  · exact depthSixAHNHNARepairPage611_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
