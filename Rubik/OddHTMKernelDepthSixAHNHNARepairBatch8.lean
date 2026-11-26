module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage48Slice0_checked :
    checkDepthSixAHNHNARepairSlice 48 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage48_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 48 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage48Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage49Slice0_checked :
    checkDepthSixAHNHNARepairSlice 49 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage49_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 49 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage49Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage50Slice0_checked :
    checkDepthSixAHNHNARepairSlice 50 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage50_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 50 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage50Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage51Slice0_checked :
    checkDepthSixAHNHNARepairSlice 51 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage51_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 51 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage51Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage52Slice0_checked :
    checkDepthSixAHNHNARepairSlice 52 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage52_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 52 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage52Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage53Slice0_checked :
    checkDepthSixAHNHNARepairSlice 53 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage53_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 53 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage53Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch8_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 8 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage48_checked slot
  · exact depthSixAHNHNARepairPage49_checked slot
  · exact depthSixAHNHNARepairPage50_checked slot
  · exact depthSixAHNHNARepairPage51_checked slot
  · exact depthSixAHNHNARepairPage52_checked slot
  · exact depthSixAHNHNARepairPage53_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
