module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage114Slice0_checked :
    checkDepthSixAHNHNARepairSlice 114 0 49 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage114Slice1_checked :
    checkDepthSixAHNHNARepairSlice 114 49 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage114Slice2_checked :
    checkDepthSixAHNHNARepairSlice 114 50 14 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage114_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 114 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage114Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage114Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage114Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage115Slice0_checked :
    checkDepthSixAHNHNARepairSlice 115 0 30 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage115Slice1_checked :
    checkDepthSixAHNHNARepairSlice 115 30 6 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage115Slice2_checked :
    checkDepthSixAHNHNARepairSlice 115 36 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage115Slice3_checked :
    checkDepthSixAHNHNARepairSlice 115 37 27 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage115_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 115 slot = true := by
  by_cases h0 : slot.val < 30
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage115Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 36
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage115Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage115Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage115Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage116Slice0_checked :
    checkDepthSixAHNHNARepairSlice 116 0 26 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage116Slice1_checked :
    checkDepthSixAHNHNARepairSlice 116 26 38 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage116_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 116 slot = true := by
  by_cases h0 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage116Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage116Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage117Slice0_checked :
    checkDepthSixAHNHNARepairSlice 117 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage117_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 117 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage117Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage118Slice0_checked :
    checkDepthSixAHNHNARepairSlice 118 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage118_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 118 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage118Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage119Slice0_checked :
    checkDepthSixAHNHNARepairSlice 119 0 49 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage119Slice1_checked :
    checkDepthSixAHNHNARepairSlice 119 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage119_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 119 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage119Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage119Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch19_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 19 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage114_checked slot
  · exact depthSixAHNHNARepairPage115_checked slot
  · exact depthSixAHNHNARepairPage116_checked slot
  · exact depthSixAHNHNARepairPage117_checked slot
  · exact depthSixAHNHNARepairPage118_checked slot
  · exact depthSixAHNHNARepairPage119_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
