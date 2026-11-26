module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage156Slice0_checked :
    checkDepthSixAHNHNARepairSlice 156 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage156_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 156 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage156Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage157Slice0_checked :
    checkDepthSixAHNHNARepairSlice 157 0 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage157Slice1_checked :
    checkDepthSixAHNHNARepairSlice 157 43 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage157Slice2_checked :
    checkDepthSixAHNHNARepairSlice 157 47 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage157Slice3_checked :
    checkDepthSixAHNHNARepairSlice 157 48 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage157Slice4_checked :
    checkDepthSixAHNHNARepairSlice 157 52 12 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage157_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 157 slot = true := by
  by_cases h0 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage157Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage157Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 48
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage157Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage157Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage157Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage158Slice0_checked :
    checkDepthSixAHNHNARepairSlice 158 0 46 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage158Slice1_checked :
    checkDepthSixAHNHNARepairSlice 158 46 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage158Slice2_checked :
    checkDepthSixAHNHNARepairSlice 158 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage158_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 158 slot = true := by
  by_cases h0 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage158Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage158Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage158Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage159Slice0_checked :
    checkDepthSixAHNHNARepairSlice 159 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage159_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 159 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage159Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage160Slice0_checked :
    checkDepthSixAHNHNARepairSlice 160 0 22 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage160Slice1_checked :
    checkDepthSixAHNHNARepairSlice 160 22 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage160Slice2_checked :
    checkDepthSixAHNHNARepairSlice 160 25 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage160Slice3_checked :
    checkDepthSixAHNHNARepairSlice 160 57 7 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage160_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 160 slot = true := by
  by_cases h0 : slot.val < 22
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage160Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage160Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage160Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage160Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage161Slice0_checked :
    checkDepthSixAHNHNARepairSlice 161 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage161_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 161 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage161Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch26_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 26 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage156_checked slot
  · exact depthSixAHNHNARepairPage157_checked slot
  · exact depthSixAHNHNARepairPage158_checked slot
  · exact depthSixAHNHNARepairPage159_checked slot
  · exact depthSixAHNHNARepairPage160_checked slot
  · exact depthSixAHNHNARepairPage161_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
