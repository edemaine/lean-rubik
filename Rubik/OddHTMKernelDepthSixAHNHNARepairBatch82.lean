module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage492Slice0_checked :
    checkDepthSixAHNHNARepairSlice 492 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage492_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 492 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage492Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage493Slice0_checked :
    checkDepthSixAHNHNARepairSlice 493 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage493_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 493 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage493Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage494Slice0_checked :
    checkDepthSixAHNHNARepairSlice 494 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage494_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 494 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage494Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage495Slice0_checked :
    checkDepthSixAHNHNARepairSlice 495 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage495_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 495 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage495Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage496Slice0_checked :
    checkDepthSixAHNHNARepairSlice 496 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage496_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 496 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage496Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage497Slice0_checked :
    checkDepthSixAHNHNARepairSlice 497 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage497_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 497 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage497Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch82_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 82 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage492_checked slot
  · exact depthSixAHNHNARepairPage493_checked slot
  · exact depthSixAHNHNARepairPage494_checked slot
  · exact depthSixAHNHNARepairPage495_checked slot
  · exact depthSixAHNHNARepairPage496_checked slot
  · exact depthSixAHNHNARepairPage497_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
