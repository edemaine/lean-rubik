module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage180Slice0_checked :
    checkDepthSixAHNHNARepairSlice 180 0 11 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage180Slice1_checked :
    checkDepthSixAHNHNARepairSlice 180 11 24 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage180Slice2_checked :
    checkDepthSixAHNHNARepairSlice 180 35 29 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage180_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 180 slot = true := by
  by_cases h0 : slot.val < 11
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage180Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage180Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage180Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage181Slice0_checked :
    checkDepthSixAHNHNARepairSlice 181 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage181_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 181 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage181Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage182Slice0_checked :
    checkDepthSixAHNHNARepairSlice 182 0 63 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage182Slice1_checked :
    checkDepthSixAHNHNARepairSlice 182 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage182_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 182 slot = true := by
  by_cases h0 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage182Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage182Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage183Slice0_checked :
    checkDepthSixAHNHNARepairSlice 183 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage183_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 183 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage183Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage184Slice0_checked :
    checkDepthSixAHNHNARepairSlice 184 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage184_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 184 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage184Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage185Slice0_checked :
    checkDepthSixAHNHNARepairSlice 185 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage185_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 185 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage185Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch30_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 30 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage180_checked slot
  · exact depthSixAHNHNARepairPage181_checked slot
  · exact depthSixAHNHNARepairPage182_checked slot
  · exact depthSixAHNHNARepairPage183_checked slot
  · exact depthSixAHNHNARepairPage184_checked slot
  · exact depthSixAHNHNARepairPage185_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
