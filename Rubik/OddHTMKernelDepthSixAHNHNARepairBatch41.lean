module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage246Slice0_checked :
    checkDepthSixAHNHNARepairSlice 246 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage246_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 246 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage246Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage247Slice0_checked :
    checkDepthSixAHNHNARepairSlice 247 0 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage247Slice1_checked :
    checkDepthSixAHNHNARepairSlice 247 16 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage247Slice2_checked :
    checkDepthSixAHNHNARepairSlice 247 17 27 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage247Slice3_checked :
    checkDepthSixAHNHNARepairSlice 247 44 11 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage247Slice4_checked :
    checkDepthSixAHNHNARepairSlice 247 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage247_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 247 slot = true := by
  by_cases h0 : slot.val < 16
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage247Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 17
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage247Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage247Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage247Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage247Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage248Slice0_checked :
    checkDepthSixAHNHNARepairSlice 248 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage248_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 248 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage248Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage249Slice0_checked :
    checkDepthSixAHNHNARepairSlice 249 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage249_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 249 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage249Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage250Slice0_checked :
    checkDepthSixAHNHNARepairSlice 250 0 61 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage250Slice1_checked :
    checkDepthSixAHNHNARepairSlice 250 61 3 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage250_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 250 slot = true := by
  by_cases h0 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage250Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage250Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage251Slice0_checked :
    checkDepthSixAHNHNARepairSlice 251 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage251Slice1_checked :
    checkDepthSixAHNHNARepairSlice 251 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage251_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 251 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage251Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage251Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch41_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 41 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage246_checked slot
  · exact depthSixAHNHNARepairPage247_checked slot
  · exact depthSixAHNHNARepairPage248_checked slot
  · exact depthSixAHNHNARepairPage249_checked slot
  · exact depthSixAHNHNARepairPage250_checked slot
  · exact depthSixAHNHNARepairPage251_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
