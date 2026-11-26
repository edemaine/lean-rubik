module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage486Slice0_checked :
    checkDepthSixAHNHNARepairSlice 486 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage486_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 486 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage486Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage487Slice0_checked :
    checkDepthSixAHNHNARepairSlice 487 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage487_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 487 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage487Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage488Slice0_checked :
    checkDepthSixAHNHNARepairSlice 488 0 63 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage488Slice1_checked :
    checkDepthSixAHNHNARepairSlice 488 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage488_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 488 slot = true := by
  by_cases h0 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage488Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage488Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage489Slice0_checked :
    checkDepthSixAHNHNARepairSlice 489 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage489_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 489 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage489Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage490Slice0_checked :
    checkDepthSixAHNHNARepairSlice 490 0 57 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage490Slice1_checked :
    checkDepthSixAHNHNARepairSlice 490 57 7 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage490_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 490 slot = true := by
  by_cases h0 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage490Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage490Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage491Slice0_checked :
    checkDepthSixAHNHNARepairSlice 491 0 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage491Slice1_checked :
    checkDepthSixAHNHNARepairSlice 491 19 45 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage491_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 491 slot = true := by
  by_cases h0 : slot.val < 19
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage491Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage491Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch81_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 81 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage486_checked slot
  · exact depthSixAHNHNARepairPage487_checked slot
  · exact depthSixAHNHNARepairPage488_checked slot
  · exact depthSixAHNHNARepairPage489_checked slot
  · exact depthSixAHNHNARepairPage490_checked slot
  · exact depthSixAHNHNARepairPage491_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
