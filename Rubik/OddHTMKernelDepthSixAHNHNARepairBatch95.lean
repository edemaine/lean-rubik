module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage570Slice0_checked :
    checkDepthSixAHNHNARepairSlice 570 0 52 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage570Slice1_checked :
    checkDepthSixAHNHNARepairSlice 570 52 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage570Slice2_checked :
    checkDepthSixAHNHNARepairSlice 570 53 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage570Slice3_checked :
    checkDepthSixAHNHNARepairSlice 570 57 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage570Slice4_checked :
    checkDepthSixAHNHNARepairSlice 570 58 6 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage570_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 570 slot = true := by
  by_cases h0 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage570Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage570Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage570Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage570Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage570Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage571Slice0_checked :
    checkDepthSixAHNHNARepairSlice 571 0 59 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage571Slice1_checked :
    checkDepthSixAHNHNARepairSlice 571 59 5 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage571_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 571 slot = true := by
  by_cases h0 : slot.val < 59
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage571Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage571Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage572Slice0_checked :
    checkDepthSixAHNHNARepairSlice 572 0 9 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage572Slice1_checked :
    checkDepthSixAHNHNARepairSlice 572 9 55 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage572_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 572 slot = true := by
  by_cases h0 : slot.val < 9
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage572Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage572Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage573Slice0_checked :
    checkDepthSixAHNHNARepairSlice 573 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage573_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 573 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage573Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage574Slice0_checked :
    checkDepthSixAHNHNARepairSlice 574 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage574_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 574 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage574Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage575Slice0_checked :
    checkDepthSixAHNHNARepairSlice 575 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage575_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 575 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage575Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch95_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 95 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage570_checked slot
  · exact depthSixAHNHNARepairPage571_checked slot
  · exact depthSixAHNHNARepairPage572_checked slot
  · exact depthSixAHNHNARepairPage573_checked slot
  · exact depthSixAHNHNARepairPage574_checked slot
  · exact depthSixAHNHNARepairPage575_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
