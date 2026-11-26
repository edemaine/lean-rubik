module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage600Slice0_checked :
    checkDepthSixAHNHNARepairSlice 600 0 50 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage600Slice1_checked :
    checkDepthSixAHNHNARepairSlice 600 50 14 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage600_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 600 slot = true := by
  by_cases h0 : slot.val < 50
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage600Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage600Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage601Slice0_checked :
    checkDepthSixAHNHNARepairSlice 601 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage601_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 601 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage601Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage602Slice0_checked :
    checkDepthSixAHNHNARepairSlice 602 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage602_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 602 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage602Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage603Slice0_checked :
    checkDepthSixAHNHNARepairSlice 603 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage603_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 603 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage603Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage604Slice0_checked :
    checkDepthSixAHNHNARepairSlice 604 0 13 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage604Slice1_checked :
    checkDepthSixAHNHNARepairSlice 604 13 8 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage604Slice2_checked :
    checkDepthSixAHNHNARepairSlice 604 21 5 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage604Slice3_checked :
    checkDepthSixAHNHNARepairSlice 604 26 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage604Slice4_checked :
    checkDepthSixAHNHNARepairSlice 604 30 34 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage604_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 604 slot = true := by
  by_cases h0 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage604Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 21
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage604Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage604Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 30
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage604Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage604Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage605Slice0_checked :
    checkDepthSixAHNHNARepairSlice 605 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage605_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 605 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage605Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch100_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 100 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage600_checked slot
  · exact depthSixAHNHNARepairPage601_checked slot
  · exact depthSixAHNHNARepairPage602_checked slot
  · exact depthSixAHNHNARepairPage603_checked slot
  · exact depthSixAHNHNARepairPage604_checked slot
  · exact depthSixAHNHNARepairPage605_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
