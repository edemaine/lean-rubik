module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage276Slice0_checked :
    checkDepthSixAHNHNARepairSlice 276 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage276_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 276 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage276Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage277Slice0_checked :
    checkDepthSixAHNHNARepairSlice 277 0 62 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage277Slice1_checked :
    checkDepthSixAHNHNARepairSlice 277 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage277_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 277 slot = true := by
  by_cases h0 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage277Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage277Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage278Slice0_checked :
    checkDepthSixAHNHNARepairSlice 278 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage278_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 278 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage278Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage279Slice0_checked :
    checkDepthSixAHNHNARepairSlice 279 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage279Slice1_checked :
    checkDepthSixAHNHNARepairSlice 279 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage279_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 279 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage279Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage279Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage280Slice0_checked :
    checkDepthSixAHNHNARepairSlice 280 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage280_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 280 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage280Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage281Slice0_checked :
    checkDepthSixAHNHNARepairSlice 281 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage281_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 281 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage281Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch46_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 46 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage276_checked slot
  · exact depthSixAHNHNARepairPage277_checked slot
  · exact depthSixAHNHNARepairPage278_checked slot
  · exact depthSixAHNHNARepairPage279_checked slot
  · exact depthSixAHNHNARepairPage280_checked slot
  · exact depthSixAHNHNARepairPage281_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
