module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage420Slice0_checked :
    checkDepthSixAHNHNARepairSlice 420 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage420_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 420 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage420Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage421Slice0_checked :
    checkDepthSixAHNHNARepairSlice 421 0 33 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage421Slice1_checked :
    checkDepthSixAHNHNARepairSlice 421 33 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage421Slice2_checked :
    checkDepthSixAHNHNARepairSlice 421 34 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage421Slice3_checked :
    checkDepthSixAHNHNARepairSlice 421 49 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage421Slice4_checked :
    checkDepthSixAHNHNARepairSlice 421 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage421_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 421 slot = true := by
  by_cases h0 : slot.val < 33
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage421Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 34
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage421Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage421Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage421Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage421Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage422Slice0_checked :
    checkDepthSixAHNHNARepairSlice 422 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage422_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 422 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage422Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage423Slice0_checked :
    checkDepthSixAHNHNARepairSlice 423 0 61 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage423Slice1_checked :
    checkDepthSixAHNHNARepairSlice 423 61 3 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage423_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 423 slot = true := by
  by_cases h0 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage423Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage423Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage424Slice0_checked :
    checkDepthSixAHNHNARepairSlice 424 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage424_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 424 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage424Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage425Slice0_checked :
    checkDepthSixAHNHNARepairSlice 425 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage425_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 425 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage425Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch70_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 70 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage420_checked slot
  · exact depthSixAHNHNARepairPage421_checked slot
  · exact depthSixAHNHNARepairPage422_checked slot
  · exact depthSixAHNHNARepairPage423_checked slot
  · exact depthSixAHNHNARepairPage424_checked slot
  · exact depthSixAHNHNARepairPage425_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
