module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage432Slice0_checked :
    checkDepthSixAHNHNARepairSlice 432 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage432_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 432 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage432Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage433Slice0_checked :
    checkDepthSixAHNHNARepairSlice 433 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage433_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 433 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage433Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage434Slice0_checked :
    checkDepthSixAHNHNARepairSlice 434 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage434_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 434 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage434Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage435Slice0_checked :
    checkDepthSixAHNHNARepairSlice 435 0 59 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage435Slice1_checked :
    checkDepthSixAHNHNARepairSlice 435 59 5 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage435_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 435 slot = true := by
  by_cases h0 : slot.val < 59
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage435Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage435Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage436Slice0_checked :
    checkDepthSixAHNHNARepairSlice 436 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage436_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 436 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage436Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage437Slice0_checked :
    checkDepthSixAHNHNARepairSlice 437 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage437_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 437 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage437Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch72_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 72 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage432_checked slot
  · exact depthSixAHNHNARepairPage433_checked slot
  · exact depthSixAHNHNARepairPage434_checked slot
  · exact depthSixAHNHNARepairPage435_checked slot
  · exact depthSixAHNHNARepairPage436_checked slot
  · exact depthSixAHNHNARepairPage437_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
