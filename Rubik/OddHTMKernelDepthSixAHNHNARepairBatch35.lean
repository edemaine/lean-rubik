module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage210Slice0_checked :
    checkDepthSixAHNHNARepairSlice 210 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage210_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 210 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage210Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage211Slice0_checked :
    checkDepthSixAHNHNARepairSlice 211 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage211_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 211 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage211Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage212Slice0_checked :
    checkDepthSixAHNHNARepairSlice 212 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage212_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 212 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage212Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage213Slice0_checked :
    checkDepthSixAHNHNARepairSlice 213 0 21 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage213Slice1_checked :
    checkDepthSixAHNHNARepairSlice 213 21 28 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage213Slice2_checked :
    checkDepthSixAHNHNARepairSlice 213 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage213_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 213 slot = true := by
  by_cases h0 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage213Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage213Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage213Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage214Slice0_checked :
    checkDepthSixAHNHNARepairSlice 214 0 37 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage214Slice1_checked :
    checkDepthSixAHNHNARepairSlice 214 37 27 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage214_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 214 slot = true := by
  by_cases h0 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage214Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage214Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage215Slice0_checked :
    checkDepthSixAHNHNARepairSlice 215 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage215Slice1_checked :
    checkDepthSixAHNHNARepairSlice 215 31 23 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage215Slice2_checked :
    checkDepthSixAHNHNARepairSlice 215 54 10 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage215_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 215 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage215Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 54
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage215Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage215Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch35_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 35 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage210_checked slot
  · exact depthSixAHNHNARepairPage211_checked slot
  · exact depthSixAHNHNARepairPage212_checked slot
  · exact depthSixAHNHNARepairPage213_checked slot
  · exact depthSixAHNHNARepairPage214_checked slot
  · exact depthSixAHNHNARepairPage215_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
