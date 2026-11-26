module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage312Slice0_checked :
    checkDepthSixAHNHNARepairSlice 312 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage312_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 312 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage312Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage313Slice0_checked :
    checkDepthSixAHNHNARepairSlice 313 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage313_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 313 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage313Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage314Slice0_checked :
    checkDepthSixAHNHNARepairSlice 314 0 46 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage314Slice1_checked :
    checkDepthSixAHNHNARepairSlice 314 46 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage314Slice2_checked :
    checkDepthSixAHNHNARepairSlice 314 61 3 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage314_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 314 slot = true := by
  by_cases h0 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage314Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage314Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage314Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage315Slice0_checked :
    checkDepthSixAHNHNARepairSlice 315 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage315_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 315 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage315Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage316Slice0_checked :
    checkDepthSixAHNHNARepairSlice 316 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage316_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 316 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage316Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage317Slice0_checked :
    checkDepthSixAHNHNARepairSlice 317 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage317_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 317 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage317Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch52_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 52 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage312_checked slot
  · exact depthSixAHNHNARepairPage313_checked slot
  · exact depthSixAHNHNARepairPage314_checked slot
  · exact depthSixAHNHNARepairPage315_checked slot
  · exact depthSixAHNHNARepairPage316_checked slot
  · exact depthSixAHNHNARepairPage317_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
