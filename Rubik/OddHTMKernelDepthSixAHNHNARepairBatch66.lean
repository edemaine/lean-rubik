module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage396Slice0_checked :
    checkDepthSixAHNHNARepairSlice 396 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage396_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 396 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage396Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage397Slice0_checked :
    checkDepthSixAHNHNARepairSlice 397 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage397_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 397 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage397Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage398Slice0_checked :
    checkDepthSixAHNHNARepairSlice 398 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage398_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 398 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage398Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage399Slice0_checked :
    checkDepthSixAHNHNARepairSlice 399 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage399_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 399 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage399Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage400Slice0_checked :
    checkDepthSixAHNHNARepairSlice 400 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage400_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 400 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage400Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage401Slice0_checked :
    checkDepthSixAHNHNARepairSlice 401 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage401Slice1_checked :
    checkDepthSixAHNHNARepairSlice 401 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage401_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 401 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage401Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage401Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch66_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 66 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage396_checked slot
  · exact depthSixAHNHNARepairPage397_checked slot
  · exact depthSixAHNHNARepairPage398_checked slot
  · exact depthSixAHNHNARepairPage399_checked slot
  · exact depthSixAHNHNARepairPage400_checked slot
  · exact depthSixAHNHNARepairPage401_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
