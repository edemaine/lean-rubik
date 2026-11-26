module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage264Slice0_checked :
    checkDepthSixAHNHNARepairSlice 264 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage264_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 264 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage264Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage265Slice0_checked :
    checkDepthSixAHNHNARepairSlice 265 0 29 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage265Slice1_checked :
    checkDepthSixAHNHNARepairSlice 265 29 35 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage265_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 265 slot = true := by
  by_cases h0 : slot.val < 29
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage265Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage265Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage266Slice0_checked :
    checkDepthSixAHNHNARepairSlice 266 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage266Slice1_checked :
    checkDepthSixAHNHNARepairSlice 266 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage266_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 266 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage266Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage266Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage267Slice0_checked :
    checkDepthSixAHNHNARepairSlice 267 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage267_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 267 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage267Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage268Slice0_checked :
    checkDepthSixAHNHNARepairSlice 268 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage268Slice1_checked :
    checkDepthSixAHNHNARepairSlice 268 32 32 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage268_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 268 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage268Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage268Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage269Slice0_checked :
    checkDepthSixAHNHNARepairSlice 269 0 27 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage269Slice1_checked :
    checkDepthSixAHNHNARepairSlice 269 27 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage269Slice2_checked :
    checkDepthSixAHNHNARepairSlice 269 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage269_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 269 slot = true := by
  by_cases h0 : slot.val < 27
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage269Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage269Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage269Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch44_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 44 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage264_checked slot
  · exact depthSixAHNHNARepairPage265_checked slot
  · exact depthSixAHNHNARepairPage266_checked slot
  · exact depthSixAHNHNARepairPage267_checked slot
  · exact depthSixAHNHNARepairPage268_checked slot
  · exact depthSixAHNHNARepairPage269_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
