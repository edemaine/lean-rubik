module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage378Slice0_checked :
    checkDepthSixAHNHNARepairSlice 378 0 29 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage378Slice1_checked :
    checkDepthSixAHNHNARepairSlice 378 29 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage378Slice2_checked :
    checkDepthSixAHNHNARepairSlice 378 32 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage378Slice3_checked :
    checkDepthSixAHNHNARepairSlice 378 37 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage378Slice4_checked :
    checkDepthSixAHNHNARepairSlice 378 38 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage378Slice5_checked :
    checkDepthSixAHNHNARepairSlice 378 46 18 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage378_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 378 slot = true := by
  by_cases h0 : slot.val < 29
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage378Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage379Slice0_checked :
    checkDepthSixAHNHNARepairSlice 379 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage379Slice1_checked :
    checkDepthSixAHNHNARepairSlice 379 38 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage379Slice2_checked :
    checkDepthSixAHNHNARepairSlice 379 39 25 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage379_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 379 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage379Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 39
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage379Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage379Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage380Slice0_checked :
    checkDepthSixAHNHNARepairSlice 380 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage380_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 380 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage380Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage381Slice0_checked :
    checkDepthSixAHNHNARepairSlice 381 0 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage381Slice1_checked :
    checkDepthSixAHNHNARepairSlice 381 17 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage381Slice2_checked :
    checkDepthSixAHNHNARepairSlice 381 18 46 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage381_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 381 slot = true := by
  by_cases h0 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage381Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 18
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage381Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage381Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage382Slice0_checked :
    checkDepthSixAHNHNARepairSlice 382 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage382_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 382 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage382Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage383Slice0_checked :
    checkDepthSixAHNHNARepairSlice 383 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage383_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 383 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage383Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch63_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 63 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage378_checked slot
  · exact depthSixAHNHNARepairPage379_checked slot
  · exact depthSixAHNHNARepairPage380_checked slot
  · exact depthSixAHNHNARepairPage381_checked slot
  · exact depthSixAHNHNARepairPage382_checked slot
  · exact depthSixAHNHNARepairPage383_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
