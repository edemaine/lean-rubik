module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage384Slice0_checked :
    checkDepthSixAHNHNARepairSlice 384 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage384_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 384 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage384Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage385Slice0_checked :
    checkDepthSixAHNHNARepairSlice 385 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage385_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 385 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage385Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage386Slice0_checked :
    checkDepthSixAHNHNARepairSlice 386 0 61 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage386Slice1_checked :
    checkDepthSixAHNHNARepairSlice 386 61 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage386Slice2_checked :
    checkDepthSixAHNHNARepairSlice 386 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage386_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 386 slot = true := by
  by_cases h0 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage386Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage386Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage386Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage387Slice0_checked :
    checkDepthSixAHNHNARepairSlice 387 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage387_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 387 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage387Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage388Slice0_checked :
    checkDepthSixAHNHNARepairSlice 388 0 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage388Slice1_checked :
    checkDepthSixAHNHNARepairSlice 388 8 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage388Slice2_checked :
    checkDepthSixAHNHNARepairSlice 388 9 19 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage388Slice3_checked :
    checkDepthSixAHNHNARepairSlice 388 28 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage388Slice4_checked :
    checkDepthSixAHNHNARepairSlice 388 29 35 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage388_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 388 slot = true := by
  by_cases h0 : slot.val < 8
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage388Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 9
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage388Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 28
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage388Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 29
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage388Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage388Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage389Slice0_checked :
    checkDepthSixAHNHNARepairSlice 389 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage389_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 389 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage389Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch64_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 64 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage384_checked slot
  · exact depthSixAHNHNARepairPage385_checked slot
  · exact depthSixAHNHNARepairPage386_checked slot
  · exact depthSixAHNHNARepairPage387_checked slot
  · exact depthSixAHNHNARepairPage388_checked slot
  · exact depthSixAHNHNARepairPage389_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
