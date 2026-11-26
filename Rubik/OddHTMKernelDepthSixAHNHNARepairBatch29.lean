module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage174Slice0_checked :
    checkDepthSixAHNHNARepairSlice 174 0 46 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage174Slice1_checked :
    checkDepthSixAHNHNARepairSlice 174 46 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage174Slice2_checked :
    checkDepthSixAHNHNARepairSlice 174 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage174_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 174 slot = true := by
  by_cases h0 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage174Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage174Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage174Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage175Slice0_checked :
    checkDepthSixAHNHNARepairSlice 175 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage175_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 175 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage175Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage176Slice0_checked :
    checkDepthSixAHNHNARepairSlice 176 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage176_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 176 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage176Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage177Slice0_checked :
    checkDepthSixAHNHNARepairSlice 177 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage177_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 177 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage177Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage178Slice0_checked :
    checkDepthSixAHNHNARepairSlice 178 0 38 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage178Slice1_checked :
    checkDepthSixAHNHNARepairSlice 178 38 15 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage178Slice2_checked :
    checkDepthSixAHNHNARepairSlice 178 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage178_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 178 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage178Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage178Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage178Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage179Slice0_checked :
    checkDepthSixAHNHNARepairSlice 179 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage179_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 179 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage179Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch29_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 29 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage174_checked slot
  · exact depthSixAHNHNARepairPage175_checked slot
  · exact depthSixAHNHNARepairPage176_checked slot
  · exact depthSixAHNHNARepairPage177_checked slot
  · exact depthSixAHNHNARepairPage178_checked slot
  · exact depthSixAHNHNARepairPage179_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
