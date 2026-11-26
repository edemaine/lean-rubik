module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage240Slice0_checked :
    checkDepthSixAHNHNARepairSlice 240 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage240_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 240 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage240Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage241Slice0_checked :
    checkDepthSixAHNHNARepairSlice 241 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage241_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 241 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage241Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage242Slice0_checked :
    checkDepthSixAHNHNARepairSlice 242 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage242_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 242 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage242Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage243Slice0_checked :
    checkDepthSixAHNHNARepairSlice 243 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage243_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 243 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage243Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage244Slice0_checked :
    checkDepthSixAHNHNARepairSlice 244 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage244_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 244 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage244Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage245Slice0_checked :
    checkDepthSixAHNHNARepairSlice 245 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage245_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 245 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage245Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch40_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 40 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage240_checked slot
  · exact depthSixAHNHNARepairPage241_checked slot
  · exact depthSixAHNHNARepairPage242_checked slot
  · exact depthSixAHNHNARepairPage243_checked slot
  · exact depthSixAHNHNARepairPage244_checked slot
  · exact depthSixAHNHNARepairPage245_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
