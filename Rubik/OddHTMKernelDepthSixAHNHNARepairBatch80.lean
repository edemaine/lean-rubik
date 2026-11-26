module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage480Slice0_checked :
    checkDepthSixAHNHNARepairSlice 480 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage480_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 480 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage480Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage481Slice0_checked :
    checkDepthSixAHNHNARepairSlice 481 0 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage481Slice1_checked :
    checkDepthSixAHNHNARepairSlice 481 16 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage481Slice2_checked :
    checkDepthSixAHNHNARepairSlice 481 17 13 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage481Slice3_checked :
    checkDepthSixAHNHNARepairSlice 481 30 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage481Slice4_checked :
    checkDepthSixAHNHNARepairSlice 481 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage481_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 481 slot = true := by
  by_cases h0 : slot.val < 16
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage481Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage481Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 30
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage481Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage481Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage481Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage482Slice0_checked :
    checkDepthSixAHNHNARepairSlice 482 0 23 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage482Slice1_checked :
    checkDepthSixAHNHNARepairSlice 482 23 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage482Slice2_checked :
    checkDepthSixAHNHNARepairSlice 482 24 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage482Slice3_checked :
    checkDepthSixAHNHNARepairSlice 482 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage482_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 482 slot = true := by
  by_cases h0 : slot.val < 23
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage482Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage482Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage482Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage482Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage483Slice0_checked :
    checkDepthSixAHNHNARepairSlice 483 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage483_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 483 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage483Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage484Slice0_checked :
    checkDepthSixAHNHNARepairSlice 484 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage484_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 484 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage484Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage485Slice0_checked :
    checkDepthSixAHNHNARepairSlice 485 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage485_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 485 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage485Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch80_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 80 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage480_checked slot
  · exact depthSixAHNHNARepairPage481_checked slot
  · exact depthSixAHNHNARepairPage482_checked slot
  · exact depthSixAHNHNARepairPage483_checked slot
  · exact depthSixAHNHNARepairPage484_checked slot
  · exact depthSixAHNHNARepairPage485_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
