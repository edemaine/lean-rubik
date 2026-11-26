module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage462Slice0_checked :
    checkDepthSixAHNHNARepairSlice 462 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage462_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 462 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage462Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage463Slice0_checked :
    checkDepthSixAHNHNARepairSlice 463 0 55 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage463Slice1_checked :
    checkDepthSixAHNHNARepairSlice 463 55 9 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage463_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 463 slot = true := by
  by_cases h0 : slot.val < 55
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage463Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage463Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage464Slice0_checked :
    checkDepthSixAHNHNARepairSlice 464 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage464_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 464 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage464Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage465Slice0_checked :
    checkDepthSixAHNHNARepairSlice 465 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage465_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 465 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage465Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage466Slice0_checked :
    checkDepthSixAHNHNARepairSlice 466 0 13 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage466Slice1_checked :
    checkDepthSixAHNHNARepairSlice 466 13 3 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage466Slice2_checked :
    checkDepthSixAHNHNARepairSlice 466 16 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage466Slice3_checked :
    checkDepthSixAHNHNARepairSlice 466 21 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage466Slice4_checked :
    checkDepthSixAHNHNARepairSlice 466 26 23 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage466Slice5_checked :
    checkDepthSixAHNHNARepairSlice 466 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage466_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 466 slot = true := by
  by_cases h0 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 16
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage466Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage467Slice0_checked :
    checkDepthSixAHNHNARepairSlice 467 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage467_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 467 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage467Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch77_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 77 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage462_checked slot
  · exact depthSixAHNHNARepairPage463_checked slot
  · exact depthSixAHNHNARepairPage464_checked slot
  · exact depthSixAHNHNARepairPage465_checked slot
  · exact depthSixAHNHNARepairPage466_checked slot
  · exact depthSixAHNHNARepairPage467_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
