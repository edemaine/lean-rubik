module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage330Slice0_checked :
    checkDepthSixAHNHNARepairSlice 330 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage330_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 330 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage330Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage331Slice0_checked :
    checkDepthSixAHNHNARepairSlice 331 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage331_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 331 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage331Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage332Slice0_checked :
    checkDepthSixAHNHNARepairSlice 332 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage332_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 332 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage332Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage333Slice0_checked :
    checkDepthSixAHNHNARepairSlice 333 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage333_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 333 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage333Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage334Slice0_checked :
    checkDepthSixAHNHNARepairSlice 334 0 34 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage334Slice1_checked :
    checkDepthSixAHNHNARepairSlice 334 34 30 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage334_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 334 slot = true := by
  by_cases h0 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage334Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage334Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage335Slice0_checked :
    checkDepthSixAHNHNARepairSlice 335 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage335_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 335 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage335Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch55_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 55 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage330_checked slot
  · exact depthSixAHNHNARepairPage331_checked slot
  · exact depthSixAHNHNARepairPage332_checked slot
  · exact depthSixAHNHNARepairPage333_checked slot
  · exact depthSixAHNHNARepairPage334_checked slot
  · exact depthSixAHNHNARepairPage335_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
