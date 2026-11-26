module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage336Slice0_checked :
    checkDepthSixAHNHNARepairSlice 336 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage336_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 336 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage336Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage337Slice0_checked :
    checkDepthSixAHNHNARepairSlice 337 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage337_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 337 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage337Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage338Slice0_checked :
    checkDepthSixAHNHNARepairSlice 338 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage338_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 338 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage338Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage339Slice0_checked :
    checkDepthSixAHNHNARepairSlice 339 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage339Slice1_checked :
    checkDepthSixAHNHNARepairSlice 339 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage339_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 339 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage339Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage339Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage340Slice0_checked :
    checkDepthSixAHNHNARepairSlice 340 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage340_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 340 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage340Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage341Slice0_checked :
    checkDepthSixAHNHNARepairSlice 341 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage341_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 341 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage341Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch56_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 56 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage336_checked slot
  · exact depthSixAHNHNARepairPage337_checked slot
  · exact depthSixAHNHNARepairPage338_checked slot
  · exact depthSixAHNHNARepairPage339_checked slot
  · exact depthSixAHNHNARepairPage340_checked slot
  · exact depthSixAHNHNARepairPage341_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
