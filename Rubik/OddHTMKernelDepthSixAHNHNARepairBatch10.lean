module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage60Slice0_checked :
    checkDepthSixAHNHNARepairSlice 60 0 58 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage60Slice1_checked :
    checkDepthSixAHNHNARepairSlice 60 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage60_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 60 slot = true := by
  by_cases h0 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage60Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage60Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage61Slice0_checked :
    checkDepthSixAHNHNARepairSlice 61 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage61_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 61 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage61Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage62Slice0_checked :
    checkDepthSixAHNHNARepairSlice 62 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage62_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 62 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage62Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage63Slice0_checked :
    checkDepthSixAHNHNARepairSlice 63 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage63_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 63 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage63Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage64Slice0_checked :
    checkDepthSixAHNHNARepairSlice 64 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage64_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 64 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage64Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage65Slice0_checked :
    checkDepthSixAHNHNARepairSlice 65 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage65_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 65 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage65Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch10_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 10 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage60_checked slot
  · exact depthSixAHNHNARepairPage61_checked slot
  · exact depthSixAHNHNARepairPage62_checked slot
  · exact depthSixAHNHNARepairPage63_checked slot
  · exact depthSixAHNHNARepairPage64_checked slot
  · exact depthSixAHNHNARepairPage65_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
