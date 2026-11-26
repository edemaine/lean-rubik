module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage66Slice0_checked :
    checkDepthSixAHNHNARepairSlice 66 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage66Slice1_checked :
    checkDepthSixAHNHNARepairSlice 66 31 9 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage66Slice2_checked :
    checkDepthSixAHNHNARepairSlice 66 40 24 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage66_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 66 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage66Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage66Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage66Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage67Slice0_checked :
    checkDepthSixAHNHNARepairSlice 67 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage67_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 67 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage67Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage68Slice0_checked :
    checkDepthSixAHNHNARepairSlice 68 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage68Slice1_checked :
    checkDepthSixAHNHNARepairSlice 68 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage68_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 68 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage68Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage68Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage69Slice0_checked :
    checkDepthSixAHNHNARepairSlice 69 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage69_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 69 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage69Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage70Slice0_checked :
    checkDepthSixAHNHNARepairSlice 70 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage70_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 70 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage70Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage71Slice0_checked :
    checkDepthSixAHNHNARepairSlice 71 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage71Slice1_checked :
    checkDepthSixAHNHNARepairSlice 71 38 26 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage71_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 71 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage71Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage71Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch11_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 11 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage66_checked slot
  · exact depthSixAHNHNARepairPage67_checked slot
  · exact depthSixAHNHNARepairPage68_checked slot
  · exact depthSixAHNHNARepairPage69_checked slot
  · exact depthSixAHNHNARepairPage70_checked slot
  · exact depthSixAHNHNARepairPage71_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
