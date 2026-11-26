module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage534Slice0_checked :
    checkDepthSixAHNHNARepairSlice 534 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage534_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 534 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage534Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage535Slice0_checked :
    checkDepthSixAHNHNARepairSlice 535 0 40 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage535Slice1_checked :
    checkDepthSixAHNHNARepairSlice 535 40 24 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage535_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 535 slot = true := by
  by_cases h0 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage535Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage535Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage536Slice0_checked :
    checkDepthSixAHNHNARepairSlice 536 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage536_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 536 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage536Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage537Slice0_checked :
    checkDepthSixAHNHNARepairSlice 537 0 45 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage537Slice1_checked :
    checkDepthSixAHNHNARepairSlice 537 45 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage537Slice2_checked :
    checkDepthSixAHNHNARepairSlice 537 46 18 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage537_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 537 slot = true := by
  by_cases h0 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage537Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage537Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage537Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage538Slice0_checked :
    checkDepthSixAHNHNARepairSlice 538 0 24 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage538Slice1_checked :
    checkDepthSixAHNHNARepairSlice 538 24 19 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage538Slice2_checked :
    checkDepthSixAHNHNARepairSlice 538 43 21 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage538_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 538 slot = true := by
  by_cases h0 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage538Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage538Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage538Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage539Slice0_checked :
    checkDepthSixAHNHNARepairSlice 539 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage539_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 539 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage539Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch89_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 89 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage534_checked slot
  · exact depthSixAHNHNARepairPage535_checked slot
  · exact depthSixAHNHNARepairPage536_checked slot
  · exact depthSixAHNHNARepairPage537_checked slot
  · exact depthSixAHNHNARepairPage538_checked slot
  · exact depthSixAHNHNARepairPage539_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
