module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage54Slice0_checked :
    checkDepthSixAHNHNARepairSlice 54 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage54_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 54 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage54Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage55Slice0_checked :
    checkDepthSixAHNHNARepairSlice 55 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage55_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 55 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage55Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage56Slice0_checked :
    checkDepthSixAHNHNARepairSlice 56 0 52 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage56Slice1_checked :
    checkDepthSixAHNHNARepairSlice 56 52 12 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage56_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 56 slot = true := by
  by_cases h0 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage56Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage56Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage57Slice0_checked :
    checkDepthSixAHNHNARepairSlice 57 0 41 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage57Slice1_checked :
    checkDepthSixAHNHNARepairSlice 57 41 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage57Slice2_checked :
    checkDepthSixAHNHNARepairSlice 57 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage57_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 57 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage57Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage57Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage57Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage58Slice0_checked :
    checkDepthSixAHNHNARepairSlice 58 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage58_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 58 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage58Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage59Slice0_checked :
    checkDepthSixAHNHNARepairSlice 59 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage59Slice1_checked :
    checkDepthSixAHNHNARepairSlice 59 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage59_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 59 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage59Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage59Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch9_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 9 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage54_checked slot
  · exact depthSixAHNHNARepairPage55_checked slot
  · exact depthSixAHNHNARepairPage56_checked slot
  · exact depthSixAHNHNARepairPage57_checked slot
  · exact depthSixAHNHNARepairPage58_checked slot
  · exact depthSixAHNHNARepairPage59_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
