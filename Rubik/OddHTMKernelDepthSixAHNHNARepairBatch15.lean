module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage90Slice0_checked :
    checkDepthSixAHNHNARepairSlice 90 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage90_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 90 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage90Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage91Slice0_checked :
    checkDepthSixAHNHNARepairSlice 91 0 18 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage91Slice1_checked :
    checkDepthSixAHNHNARepairSlice 91 18 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage91Slice2_checked :
    checkDepthSixAHNHNARepairSlice 91 35 23 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage91Slice3_checked :
    checkDepthSixAHNHNARepairSlice 91 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage91_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 91 slot = true := by
  by_cases h0 : slot.val < 18
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage91Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage91Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage91Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage91Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage92Slice0_checked :
    checkDepthSixAHNHNARepairSlice 92 0 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage92Slice1_checked :
    checkDepthSixAHNHNARepairSlice 92 8 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage92Slice2_checked :
    checkDepthSixAHNHNARepairSlice 92 12 52 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage92_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 92 slot = true := by
  by_cases h0 : slot.val < 8
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage92Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 12
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage92Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage92Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage93Slice0_checked :
    checkDepthSixAHNHNARepairSlice 93 0 41 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage93Slice1_checked :
    checkDepthSixAHNHNARepairSlice 93 41 17 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage93Slice2_checked :
    checkDepthSixAHNHNARepairSlice 93 58 6 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage93_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 93 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage93Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage93Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage93Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage94Slice0_checked :
    checkDepthSixAHNHNARepairSlice 94 0 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage94Slice1_checked :
    checkDepthSixAHNHNARepairSlice 94 43 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage94Slice2_checked :
    checkDepthSixAHNHNARepairSlice 94 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage94_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 94 slot = true := by
  by_cases h0 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage94Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage94Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage94Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage95Slice0_checked :
    checkDepthSixAHNHNARepairSlice 95 0 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage95Slice1_checked :
    checkDepthSixAHNHNARepairSlice 95 43 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage95Slice2_checked :
    checkDepthSixAHNHNARepairSlice 95 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage95_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 95 slot = true := by
  by_cases h0 : slot.val < 43
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage95Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage95Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage95Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch15_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 15 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage90_checked slot
  · exact depthSixAHNHNARepairPage91_checked slot
  · exact depthSixAHNHNARepairPage92_checked slot
  · exact depthSixAHNHNARepairPage93_checked slot
  · exact depthSixAHNHNARepairPage94_checked slot
  · exact depthSixAHNHNARepairPage95_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
