module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage162Slice0_checked :
    checkDepthSixAHNHNARepairSlice 162 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage162_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 162 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage162Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage163Slice0_checked :
    checkDepthSixAHNHNARepairSlice 163 0 40 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage163Slice1_checked :
    checkDepthSixAHNHNARepairSlice 163 40 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage163Slice2_checked :
    checkDepthSixAHNHNARepairSlice 163 54 10 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage163_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 163 slot = true := by
  by_cases h0 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage163Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 54
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage163Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage163Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage164Slice0_checked :
    checkDepthSixAHNHNARepairSlice 164 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage164_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 164 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage164Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage165Slice0_checked :
    checkDepthSixAHNHNARepairSlice 165 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage165_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 165 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage165Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage166Slice0_checked :
    checkDepthSixAHNHNARepairSlice 166 0 27 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage166Slice1_checked :
    checkDepthSixAHNHNARepairSlice 166 27 18 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage166Slice2_checked :
    checkDepthSixAHNHNARepairSlice 166 45 19 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage166_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 166 slot = true := by
  by_cases h0 : slot.val < 27
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage166Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage166Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage166Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage167Slice0_checked :
    checkDepthSixAHNHNARepairSlice 167 0 56 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage167Slice1_checked :
    checkDepthSixAHNHNARepairSlice 167 56 8 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage167_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 167 slot = true := by
  by_cases h0 : slot.val < 56
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage167Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage167Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch27_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 27 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage162_checked slot
  · exact depthSixAHNHNARepairPage163_checked slot
  · exact depthSixAHNHNARepairPage164_checked slot
  · exact depthSixAHNHNARepairPage165_checked slot
  · exact depthSixAHNHNARepairPage166_checked slot
  · exact depthSixAHNHNARepairPage167_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
