module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage78Slice0_checked :
    checkDepthSixAHNHNARepairSlice 78 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage78_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 78 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage78Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage79Slice0_checked :
    checkDepthSixAHNHNARepairSlice 79 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage79Slice1_checked :
    checkDepthSixAHNHNARepairSlice 79 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage79_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 79 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage79Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage79Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage80Slice0_checked :
    checkDepthSixAHNHNARepairSlice 80 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage80Slice1_checked :
    checkDepthSixAHNHNARepairSlice 80 44 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage80Slice2_checked :
    checkDepthSixAHNHNARepairSlice 80 49 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage80Slice3_checked :
    checkDepthSixAHNHNARepairSlice 80 53 11 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage80_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 80 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage80Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage80Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage80Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage80Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage81Slice0_checked :
    checkDepthSixAHNHNARepairSlice 81 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage81_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 81 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage81Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage82Slice0_checked :
    checkDepthSixAHNHNARepairSlice 82 0 41 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage82Slice1_checked :
    checkDepthSixAHNHNARepairSlice 82 41 23 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage82_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 82 slot = true := by
  by_cases h0 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage82Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage82Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage83Slice0_checked :
    checkDepthSixAHNHNARepairSlice 83 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage83_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 83 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage83Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch13_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 13 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage78_checked slot
  · exact depthSixAHNHNARepairPage79_checked slot
  · exact depthSixAHNHNARepairPage80_checked slot
  · exact depthSixAHNHNARepairPage81_checked slot
  · exact depthSixAHNHNARepairPage82_checked slot
  · exact depthSixAHNHNARepairPage83_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
