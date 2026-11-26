module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage144Slice0_checked :
    checkDepthSixAHNHNARepairSlice 144 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage144_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 144 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage144Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage145Slice0_checked :
    checkDepthSixAHNHNARepairSlice 145 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage145_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 145 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage145Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage146Slice0_checked :
    checkDepthSixAHNHNARepairSlice 146 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage146_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 146 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage146Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage147Slice0_checked :
    checkDepthSixAHNHNARepairSlice 147 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage147_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 147 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage147Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage148Slice0_checked :
    checkDepthSixAHNHNARepairSlice 148 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage148_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 148 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage148Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage149Slice0_checked :
    checkDepthSixAHNHNARepairSlice 149 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage149_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 149 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage149Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch24_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 24 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage144_checked slot
  · exact depthSixAHNHNARepairPage145_checked slot
  · exact depthSixAHNHNARepairPage146_checked slot
  · exact depthSixAHNHNARepairPage147_checked slot
  · exact depthSixAHNHNARepairPage148_checked slot
  · exact depthSixAHNHNARepairPage149_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
