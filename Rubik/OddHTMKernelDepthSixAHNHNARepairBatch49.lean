module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage294Slice0_checked :
    checkDepthSixAHNHNARepairSlice 294 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage294_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 294 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage294Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage295Slice0_checked :
    checkDepthSixAHNHNARepairSlice 295 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage295_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 295 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage295Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage296Slice0_checked :
    checkDepthSixAHNHNARepairSlice 296 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage296_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 296 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage296Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage297Slice0_checked :
    checkDepthSixAHNHNARepairSlice 297 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage297_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 297 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage297Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage298Slice0_checked :
    checkDepthSixAHNHNARepairSlice 298 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage298_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 298 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage298Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage299Slice0_checked :
    checkDepthSixAHNHNARepairSlice 299 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage299_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 299 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage299Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch49_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 49 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage294_checked slot
  · exact depthSixAHNHNARepairPage295_checked slot
  · exact depthSixAHNHNARepairPage296_checked slot
  · exact depthSixAHNHNARepairPage297_checked slot
  · exact depthSixAHNHNARepairPage298_checked slot
  · exact depthSixAHNHNARepairPage299_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
