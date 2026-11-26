module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage234Slice0_checked :
    checkDepthSixAHNHNARepairSlice 234 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage234Slice1_checked :
    checkDepthSixAHNHNARepairSlice 234 32 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage234Slice2_checked :
    checkDepthSixAHNHNARepairSlice 234 46 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage234Slice3_checked :
    checkDepthSixAHNHNARepairSlice 234 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage234_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 234 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage234Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage234Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage234Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage234Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage235Slice0_checked :
    checkDepthSixAHNHNARepairSlice 235 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage235_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 235 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage235Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage236Slice0_checked :
    checkDepthSixAHNHNARepairSlice 236 0 25 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage236Slice1_checked :
    checkDepthSixAHNHNARepairSlice 236 25 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage236Slice2_checked :
    checkDepthSixAHNHNARepairSlice 236 26 38 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage236_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 236 slot = true := by
  by_cases h0 : slot.val < 25
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage236Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage236Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage236Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage237Slice0_checked :
    checkDepthSixAHNHNARepairSlice 237 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage237_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 237 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage237Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage238Slice0_checked :
    checkDepthSixAHNHNARepairSlice 238 0 40 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage238Slice1_checked :
    checkDepthSixAHNHNARepairSlice 238 40 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage238Slice2_checked :
    checkDepthSixAHNHNARepairSlice 238 41 23 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage238_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 238 slot = true := by
  by_cases h0 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage238Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage238Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage238Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage239Slice0_checked :
    checkDepthSixAHNHNARepairSlice 239 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage239_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 239 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage239Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch39_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 39 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage234_checked slot
  · exact depthSixAHNHNARepairPage235_checked slot
  · exact depthSixAHNHNARepairPage236_checked slot
  · exact depthSixAHNHNARepairPage237_checked slot
  · exact depthSixAHNHNARepairPage238_checked slot
  · exact depthSixAHNHNARepairPage239_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
