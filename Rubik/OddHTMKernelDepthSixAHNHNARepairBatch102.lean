module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage612Slice0_checked :
    checkDepthSixAHNHNARepairSlice 612 0 41 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage612Slice1_checked :
    checkDepthSixAHNHNARepairSlice 612 41 23 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage612_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 612 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage612Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage612Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage613Slice0_checked :
    checkDepthSixAHNHNARepairSlice 613 0 34 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage613Slice1_checked :
    checkDepthSixAHNHNARepairSlice 613 34 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage613Slice2_checked :
    checkDepthSixAHNHNARepairSlice 613 35 6 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage613Slice3_checked :
    checkDepthSixAHNHNARepairSlice 613 41 9 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage613Slice4_checked :
    checkDepthSixAHNHNARepairSlice 613 50 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage613Slice5_checked :
    checkDepthSixAHNHNARepairSlice 613 51 13 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage613_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 613 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage613Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage614Slice0_checked :
    checkDepthSixAHNHNARepairSlice 614 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage614_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 614 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage614Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage615Slice0_checked :
    checkDepthSixAHNHNARepairSlice 615 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage615_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 615 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage615Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage616Slice0_checked :
    checkDepthSixAHNHNARepairSlice 616 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage616_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 616 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage616Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage617Slice0_checked :
    checkDepthSixAHNHNARepairSlice 617 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage617_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 617 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage617Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch102_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 102 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage612_checked slot
  · exact depthSixAHNHNARepairPage613_checked slot
  · exact depthSixAHNHNARepairPage614_checked slot
  · exact depthSixAHNHNARepairPage615_checked slot
  · exact depthSixAHNHNARepairPage616_checked slot
  · exact depthSixAHNHNARepairPage617_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
