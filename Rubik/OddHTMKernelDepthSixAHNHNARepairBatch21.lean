module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage126Slice0_checked :
    checkDepthSixAHNHNARepairSlice 126 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage126_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 126 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage126Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage127Slice0_checked :
    checkDepthSixAHNHNARepairSlice 127 0 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage127Slice1_checked :
    checkDepthSixAHNHNARepairSlice 127 17 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage127Slice2_checked :
    checkDepthSixAHNHNARepairSlice 127 18 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage127Slice3_checked :
    checkDepthSixAHNHNARepairSlice 127 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage127_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 127 slot = true := by
  by_cases h0 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage127Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 18
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage127Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage127Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage127Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage128Slice0_checked :
    checkDepthSixAHNHNARepairSlice 128 0 49 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage128Slice1_checked :
    checkDepthSixAHNHNARepairSlice 128 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage128_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 128 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage128Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage128Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage129Slice0_checked :
    checkDepthSixAHNHNARepairSlice 129 0 50 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage129Slice1_checked :
    checkDepthSixAHNHNARepairSlice 129 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage129_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 129 slot = true := by
  by_cases h0 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage129Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage129Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage130Slice0_checked :
    checkDepthSixAHNHNARepairSlice 130 0 41 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage130Slice1_checked :
    checkDepthSixAHNHNARepairSlice 130 41 23 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage130_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 130 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage130Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage130Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage131Slice0_checked :
    checkDepthSixAHNHNARepairSlice 131 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage131_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 131 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage131Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch21_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 21 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage126_checked slot
  · exact depthSixAHNHNARepairPage127_checked slot
  · exact depthSixAHNHNARepairPage128_checked slot
  · exact depthSixAHNHNARepairPage129_checked slot
  · exact depthSixAHNHNARepairPage130_checked slot
  · exact depthSixAHNHNARepairPage131_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
