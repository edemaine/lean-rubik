module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage96Slice0_checked :
    checkDepthSixAHNHNARepairSlice 96 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage96_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 96 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage96Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage97Slice0_checked :
    checkDepthSixAHNHNARepairSlice 97 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage97_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 97 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage97Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage98Slice0_checked :
    checkDepthSixAHNHNARepairSlice 98 0 41 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage98Slice1_checked :
    checkDepthSixAHNHNARepairSlice 98 41 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage98Slice2_checked :
    checkDepthSixAHNHNARepairSlice 98 57 7 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage98_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 98 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage98Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage98Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage98Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage99Slice0_checked :
    checkDepthSixAHNHNARepairSlice 99 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage99_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 99 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage99Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage100Slice0_checked :
    checkDepthSixAHNHNARepairSlice 100 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage100_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 100 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage100Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage101Slice0_checked :
    checkDepthSixAHNHNARepairSlice 101 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage101_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 101 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage101Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch16_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 16 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage96_checked slot
  · exact depthSixAHNHNARepairPage97_checked slot
  · exact depthSixAHNHNARepairPage98_checked slot
  · exact depthSixAHNHNARepairPage99_checked slot
  · exact depthSixAHNHNARepairPage100_checked slot
  · exact depthSixAHNHNARepairPage101_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
