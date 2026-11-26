module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage624Slice0_checked :
    checkDepthSixAHNHNARepairSlice 624 0 49 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage624Slice1_checked :
    checkDepthSixAHNHNARepairSlice 624 49 15 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage624_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 624 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage624Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage624Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage625Slice0_checked :
    checkDepthSixAHNHNARepairSlice 625 0 12 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage625Slice1_checked :
    checkDepthSixAHNHNARepairSlice 625 12 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage625Slice2_checked :
    checkDepthSixAHNHNARepairSlice 625 13 51 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage625_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 625 slot = true := by
  by_cases h0 : slot.val < 12
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage625Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 13
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage625Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage625Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage626Slice0_checked :
    checkDepthSixAHNHNARepairSlice 626 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage626_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 626 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage626Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage627Slice0_checked :
    checkDepthSixAHNHNARepairSlice 627 0 32 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage627Slice1_checked :
    checkDepthSixAHNHNARepairSlice 627 32 32 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage627_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 627 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage627Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage627Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage628Slice0_checked :
    checkDepthSixAHNHNARepairSlice 628 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage628_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 628 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage628Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage629Slice0_checked :
    checkDepthSixAHNHNARepairSlice 629 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage629_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 629 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage629Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch104_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 104 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage624_checked slot
  · exact depthSixAHNHNARepairPage625_checked slot
  · exact depthSixAHNHNARepairPage626_checked slot
  · exact depthSixAHNHNARepairPage627_checked slot
  · exact depthSixAHNHNARepairPage628_checked slot
  · exact depthSixAHNHNARepairPage629_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
