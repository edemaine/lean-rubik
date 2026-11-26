module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage426Slice0_checked :
    checkDepthSixAHNHNARepairSlice 426 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage426_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 426 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage426Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage427Slice0_checked :
    checkDepthSixAHNHNARepairSlice 427 0 36 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage427Slice1_checked :
    checkDepthSixAHNHNARepairSlice 427 36 28 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage427_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 427 slot = true := by
  by_cases h0 : slot.val < 36
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage427Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage427Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage428Slice0_checked :
    checkDepthSixAHNHNARepairSlice 428 0 58 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage428Slice1_checked :
    checkDepthSixAHNHNARepairSlice 428 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage428_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 428 slot = true := by
  by_cases h0 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage428Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage428Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage429Slice0_checked :
    checkDepthSixAHNHNARepairSlice 429 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage429_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 429 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage429Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage430Slice0_checked :
    checkDepthSixAHNHNARepairSlice 430 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage430_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 430 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage430Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage431Slice0_checked :
    checkDepthSixAHNHNARepairSlice 431 0 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage431Slice1_checked :
    checkDepthSixAHNHNARepairSlice 431 15 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage431Slice2_checked :
    checkDepthSixAHNHNARepairSlice 431 34 30 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage431_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 431 slot = true := by
  by_cases h0 : slot.val < 15
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage431Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage431Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage431Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch71_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 71 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage426_checked slot
  · exact depthSixAHNHNARepairPage427_checked slot
  · exact depthSixAHNHNARepairPage428_checked slot
  · exact depthSixAHNHNARepairPage429_checked slot
  · exact depthSixAHNHNARepairPage430_checked slot
  · exact depthSixAHNHNARepairPage431_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
