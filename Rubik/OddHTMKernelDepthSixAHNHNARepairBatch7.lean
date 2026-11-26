module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage42Slice0_checked :
    checkDepthSixAHNHNARepairSlice 42 0 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage42Slice1_checked :
    checkDepthSixAHNHNARepairSlice 42 16 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage42Slice2_checked :
    checkDepthSixAHNHNARepairSlice 42 17 47 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage42_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 42 slot = true := by
  by_cases h0 : slot.val < 16
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage42Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage42Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage42Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage43Slice0_checked :
    checkDepthSixAHNHNARepairSlice 43 0 37 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage43Slice1_checked :
    checkDepthSixAHNHNARepairSlice 43 37 27 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage43_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 43 slot = true := by
  by_cases h0 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage43Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage43Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage44Slice0_checked :
    checkDepthSixAHNHNARepairSlice 44 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage44_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 44 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage44Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage45Slice0_checked :
    checkDepthSixAHNHNARepairSlice 45 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage45_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 45 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage45Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage46Slice0_checked :
    checkDepthSixAHNHNARepairSlice 46 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage46Slice1_checked :
    checkDepthSixAHNHNARepairSlice 46 55 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage46Slice2_checked :
    checkDepthSixAHNHNARepairSlice 46 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage46_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 46 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage46Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage46Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage46Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage47Slice0_checked :
    checkDepthSixAHNHNARepairSlice 47 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage47_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 47 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage47Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch7_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 7 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage42_checked slot
  · exact depthSixAHNHNARepairPage43_checked slot
  · exact depthSixAHNHNARepairPage44_checked slot
  · exact depthSixAHNHNARepairPage45_checked slot
  · exact depthSixAHNHNARepairPage46_checked slot
  · exact depthSixAHNHNARepairPage47_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
