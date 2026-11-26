module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage450Slice0_checked :
    checkDepthSixAHNHNARepairSlice 450 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage450_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 450 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage450Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage451Slice0_checked :
    checkDepthSixAHNHNARepairSlice 451 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage451Slice1_checked :
    checkDepthSixAHNHNARepairSlice 451 32 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage451Slice2_checked :
    checkDepthSixAHNHNARepairSlice 451 33 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage451Slice3_checked :
    checkDepthSixAHNHNARepairSlice 451 52 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage451Slice4_checked :
    checkDepthSixAHNHNARepairSlice 451 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage451_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 451 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage451Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage451Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage451Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage451Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage451Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage452Slice0_checked :
    checkDepthSixAHNHNARepairSlice 452 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage452_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 452 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage452Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage453Slice0_checked :
    checkDepthSixAHNHNARepairSlice 453 0 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage453Slice1_checked :
    checkDepthSixAHNHNARepairSlice 453 17 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage453Slice2_checked :
    checkDepthSixAHNHNARepairSlice 453 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage453_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 453 slot = true := by
  by_cases h0 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage453Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage453Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage453Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage454Slice0_checked :
    checkDepthSixAHNHNARepairSlice 454 0 36 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage454Slice1_checked :
    checkDepthSixAHNHNARepairSlice 454 36 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage454Slice2_checked :
    checkDepthSixAHNHNARepairSlice 454 41 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage454Slice3_checked :
    checkDepthSixAHNHNARepairSlice 454 42 22 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage454_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 454 slot = true := by
  by_cases h0 : slot.val < 36
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage454Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage454Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage454Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage454Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage455Slice0_checked :
    checkDepthSixAHNHNARepairSlice 455 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage455_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 455 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage455Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch75_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 75 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage450_checked slot
  · exact depthSixAHNHNARepairPage451_checked slot
  · exact depthSixAHNHNARepairPage452_checked slot
  · exact depthSixAHNHNARepairPage453_checked slot
  · exact depthSixAHNHNARepairPage454_checked slot
  · exact depthSixAHNHNARepairPage455_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
