module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage228Slice0_checked :
    checkDepthSixAHNHNARepairSlice 228 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage228_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 228 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage228Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage229Slice0_checked :
    checkDepthSixAHNHNARepairSlice 229 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage229_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 229 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage229Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage230Slice0_checked :
    checkDepthSixAHNHNARepairSlice 230 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage230_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 230 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage230Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage231Slice0_checked :
    checkDepthSixAHNHNARepairSlice 231 0 54 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage231Slice1_checked :
    checkDepthSixAHNHNARepairSlice 231 54 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage231Slice2_checked :
    checkDepthSixAHNHNARepairSlice 231 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage231_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 231 slot = true := by
  by_cases h0 : slot.val < 54
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage231Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage231Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage231Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage232Slice0_checked :
    checkDepthSixAHNHNARepairSlice 232 0 39 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage232Slice1_checked :
    checkDepthSixAHNHNARepairSlice 232 39 25 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage232_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 232 slot = true := by
  by_cases h0 : slot.val < 39
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage232Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage232Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage233Slice0_checked :
    checkDepthSixAHNHNARepairSlice 233 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage233_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 233 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage233Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch38_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 38 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage228_checked slot
  · exact depthSixAHNHNARepairPage229_checked slot
  · exact depthSixAHNHNARepairPage230_checked slot
  · exact depthSixAHNHNARepairPage231_checked slot
  · exact depthSixAHNHNARepairPage232_checked slot
  · exact depthSixAHNHNARepairPage233_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
