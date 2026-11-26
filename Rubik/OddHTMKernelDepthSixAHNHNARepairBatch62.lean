module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage372Slice0_checked :
    checkDepthSixAHNHNARepairSlice 372 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage372_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 372 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage372Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage373Slice0_checked :
    checkDepthSixAHNHNARepairSlice 373 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage373_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 373 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage373Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage374Slice0_checked :
    checkDepthSixAHNHNARepairSlice 374 0 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage374Slice1_checked :
    checkDepthSixAHNHNARepairSlice 374 43 21 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage374_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 374 slot = true := by
  by_cases h0 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage374Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage374Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage375Slice0_checked :
    checkDepthSixAHNHNARepairSlice 375 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage375_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 375 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage375Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage376Slice0_checked :
    checkDepthSixAHNHNARepairSlice 376 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage376_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 376 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage376Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage377Slice0_checked :
    checkDepthSixAHNHNARepairSlice 377 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage377_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 377 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage377Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch62_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 62 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage372_checked slot
  · exact depthSixAHNHNARepairPage373_checked slot
  · exact depthSixAHNHNARepairPage374_checked slot
  · exact depthSixAHNHNARepairPage375_checked slot
  · exact depthSixAHNHNARepairPage376_checked slot
  · exact depthSixAHNHNARepairPage377_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
