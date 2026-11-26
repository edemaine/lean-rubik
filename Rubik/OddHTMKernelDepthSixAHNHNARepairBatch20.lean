module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage120Slice0_checked :
    checkDepthSixAHNHNARepairSlice 120 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage120_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 120 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage120Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage121Slice0_checked :
    checkDepthSixAHNHNARepairSlice 121 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage121Slice1_checked :
    checkDepthSixAHNHNARepairSlice 121 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage121_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 121 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage121Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage121Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage122Slice0_checked :
    checkDepthSixAHNHNARepairSlice 122 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage122_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 122 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage122Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage123Slice0_checked :
    checkDepthSixAHNHNARepairSlice 123 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage123_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 123 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage123Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage124Slice0_checked :
    checkDepthSixAHNHNARepairSlice 124 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage124_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 124 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage124Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage125Slice0_checked :
    checkDepthSixAHNHNARepairSlice 125 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage125_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 125 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage125Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch20_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 20 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage120_checked slot
  · exact depthSixAHNHNARepairPage121_checked slot
  · exact depthSixAHNHNARepairPage122_checked slot
  · exact depthSixAHNHNARepairPage123_checked slot
  · exact depthSixAHNHNARepairPage124_checked slot
  · exact depthSixAHNHNARepairPage125_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
