module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage318Slice0_checked :
    checkDepthSixAHNHNARepairSlice 318 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage318_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 318 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage318Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage319Slice0_checked :
    checkDepthSixAHNHNARepairSlice 319 0 18 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage319Slice1_checked :
    checkDepthSixAHNHNARepairSlice 319 18 46 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage319_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 319 slot = true := by
  by_cases h0 : slot.val < 18
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage319Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage319Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage320Slice0_checked :
    checkDepthSixAHNHNARepairSlice 320 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage320_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 320 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage320Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage321Slice0_checked :
    checkDepthSixAHNHNARepairSlice 321 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage321Slice1_checked :
    checkDepthSixAHNHNARepairSlice 321 44 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage321Slice2_checked :
    checkDepthSixAHNHNARepairSlice 321 45 19 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage321_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 321 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage321Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage321Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage321Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage322Slice0_checked :
    checkDepthSixAHNHNARepairSlice 322 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage322Slice1_checked :
    checkDepthSixAHNHNARepairSlice 322 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage322_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 322 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage322Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage322Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage323Slice0_checked :
    checkDepthSixAHNHNARepairSlice 323 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage323Slice1_checked :
    checkDepthSixAHNHNARepairSlice 323 38 26 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage323_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 323 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage323Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage323Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch53_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 53 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage318_checked slot
  · exact depthSixAHNHNARepairPage319_checked slot
  · exact depthSixAHNHNARepairPage320_checked slot
  · exact depthSixAHNHNARepairPage321_checked slot
  · exact depthSixAHNHNARepairPage322_checked slot
  · exact depthSixAHNHNARepairPage323_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
