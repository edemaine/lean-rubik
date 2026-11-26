module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage354Slice0_checked :
    checkDepthSixAHNHNARepairSlice 354 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage354_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 354 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage354Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage355Slice0_checked :
    checkDepthSixAHNHNARepairSlice 355 0 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage355Slice1_checked :
    checkDepthSixAHNHNARepairSlice 355 34 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage355Slice2_checked :
    checkDepthSixAHNHNARepairSlice 355 50 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage355Slice3_checked :
    checkDepthSixAHNHNARepairSlice 355 51 13 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage355_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 355 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage355Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage355Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage355Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage355Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage356Slice0_checked :
    checkDepthSixAHNHNARepairSlice 356 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage356Slice1_checked :
    checkDepthSixAHNHNARepairSlice 356 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage356_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 356 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage356Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage356Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage357Slice0_checked :
    checkDepthSixAHNHNARepairSlice 357 0 56 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage357Slice1_checked :
    checkDepthSixAHNHNARepairSlice 357 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage357_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 357 slot = true := by
  by_cases h0 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage357Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage357Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage358Slice0_checked :
    checkDepthSixAHNHNARepairSlice 358 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage358_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 358 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage358Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage359Slice0_checked :
    checkDepthSixAHNHNARepairSlice 359 0 49 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage359Slice1_checked :
    checkDepthSixAHNHNARepairSlice 359 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage359_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 359 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage359Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage359Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch59_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 59 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage354_checked slot
  · exact depthSixAHNHNARepairPage355_checked slot
  · exact depthSixAHNHNARepairPage356_checked slot
  · exact depthSixAHNHNARepairPage357_checked slot
  · exact depthSixAHNHNARepairPage358_checked slot
  · exact depthSixAHNHNARepairPage359_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
