module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage366Slice0_checked :
    checkDepthSixAHNHNARepairSlice 366 0 42 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage366Slice1_checked :
    checkDepthSixAHNHNARepairSlice 366 42 22 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage366_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 366 slot = true := by
  by_cases h0 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage366Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage366Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage367Slice0_checked :
    checkDepthSixAHNHNARepairSlice 367 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage367_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 367 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage367Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage368Slice0_checked :
    checkDepthSixAHNHNARepairSlice 368 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage368_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 368 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage368Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage369Slice0_checked :
    checkDepthSixAHNHNARepairSlice 369 0 2 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice1_checked :
    checkDepthSixAHNHNARepairSlice 369 2 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice2_checked :
    checkDepthSixAHNHNARepairSlice 369 3 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice3_checked :
    checkDepthSixAHNHNARepairSlice 369 18 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice4_checked :
    checkDepthSixAHNHNARepairSlice 369 19 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice5_checked :
    checkDepthSixAHNHNARepairSlice 369 27 7 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice6_checked :
    checkDepthSixAHNHNARepairSlice 369 34 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage369Slice7_checked :
    checkDepthSixAHNHNARepairSlice 369 35 29 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage369_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 369 slot = true := by
  by_cases h0 : slot.val < 2
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 3
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 18
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 19
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 27
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice4_checked slot (by omega) (by omega)
  by_cases h5 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice5_checked slot (by omega) (by omega)
  by_cases h6 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice6_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage369Slice7_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage370Slice0_checked :
    checkDepthSixAHNHNARepairSlice 370 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage370_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 370 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage370Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage371Slice0_checked :
    checkDepthSixAHNHNARepairSlice 371 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage371_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 371 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage371Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch61_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 61 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage366_checked slot
  · exact depthSixAHNHNARepairPage367_checked slot
  · exact depthSixAHNHNARepairPage368_checked slot
  · exact depthSixAHNHNARepairPage369_checked slot
  · exact depthSixAHNHNARepairPage370_checked slot
  · exact depthSixAHNHNARepairPage371_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
