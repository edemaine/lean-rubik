module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage108Slice0_checked :
    checkDepthSixAHNHNARepairSlice 108 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage108_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 108 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage108Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage109Slice0_checked :
    checkDepthSixAHNHNARepairSlice 109 0 49 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage109Slice1_checked :
    checkDepthSixAHNHNARepairSlice 109 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage109_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 109 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage109Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage109Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage110Slice0_checked :
    checkDepthSixAHNHNARepairSlice 110 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage110_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 110 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage110Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage111Slice0_checked :
    checkDepthSixAHNHNARepairSlice 111 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage111_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 111 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage111Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage112Slice0_checked :
    checkDepthSixAHNHNARepairSlice 112 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage112_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 112 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage112Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage113Slice0_checked :
    checkDepthSixAHNHNARepairSlice 113 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage113Slice1_checked :
    checkDepthSixAHNHNARepairSlice 113 32 18 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage113Slice2_checked :
    checkDepthSixAHNHNARepairSlice 113 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage113_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 113 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage113Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage113Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage113Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch18_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 18 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage108_checked slot
  · exact depthSixAHNHNARepairPage109_checked slot
  · exact depthSixAHNHNARepairPage110_checked slot
  · exact depthSixAHNHNARepairPage111_checked slot
  · exact depthSixAHNHNARepairPage112_checked slot
  · exact depthSixAHNHNARepairPage113_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
