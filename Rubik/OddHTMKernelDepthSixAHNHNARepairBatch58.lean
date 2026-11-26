module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage348Slice0_checked :
    checkDepthSixAHNHNARepairSlice 348 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage348_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 348 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage348Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage349Slice0_checked :
    checkDepthSixAHNHNARepairSlice 349 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage349_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 349 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage349Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage350Slice0_checked :
    checkDepthSixAHNHNARepairSlice 350 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage350_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 350 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage350Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage351Slice0_checked :
    checkDepthSixAHNHNARepairSlice 351 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage351_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 351 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage351Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage352Slice0_checked :
    checkDepthSixAHNHNARepairSlice 352 0 40 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage352Slice1_checked :
    checkDepthSixAHNHNARepairSlice 352 40 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage352Slice2_checked :
    checkDepthSixAHNHNARepairSlice 352 54 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage352Slice3_checked :
    checkDepthSixAHNHNARepairSlice 352 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage352_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 352 slot = true := by
  by_cases h0 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage352Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 54
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage352Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage352Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage352Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage353Slice0_checked :
    checkDepthSixAHNHNARepairSlice 353 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage353_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 353 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage353Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch58_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 58 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage348_checked slot
  · exact depthSixAHNHNARepairPage349_checked slot
  · exact depthSixAHNHNARepairPage350_checked slot
  · exact depthSixAHNHNARepairPage351_checked slot
  · exact depthSixAHNHNARepairPage352_checked slot
  · exact depthSixAHNHNARepairPage353_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
