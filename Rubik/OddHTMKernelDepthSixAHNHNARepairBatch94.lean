module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage564Slice0_checked :
    checkDepthSixAHNHNARepairSlice 564 0 29 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage564Slice1_checked :
    checkDepthSixAHNHNARepairSlice 564 29 8 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage564Slice2_checked :
    checkDepthSixAHNHNARepairSlice 564 37 27 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage564_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 564 slot = true := by
  by_cases h0 : slot.val < 29
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage564Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage564Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage564Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage565Slice0_checked :
    checkDepthSixAHNHNARepairSlice 565 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage565_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 565 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage565Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage566Slice0_checked :
    checkDepthSixAHNHNARepairSlice 566 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage566_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 566 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage566Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage567Slice0_checked :
    checkDepthSixAHNHNARepairSlice 567 0 45 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage567Slice1_checked :
    checkDepthSixAHNHNARepairSlice 567 45 19 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage567_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 567 slot = true := by
  by_cases h0 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage567Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage567Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage568Slice0_checked :
    checkDepthSixAHNHNARepairSlice 568 0 12 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage568Slice1_checked :
    checkDepthSixAHNHNARepairSlice 568 12 52 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage568_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 568 slot = true := by
  by_cases h0 : slot.val < 12
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage568Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage568Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage569Slice0_checked :
    checkDepthSixAHNHNARepairSlice 569 0 52 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage569Slice1_checked :
    checkDepthSixAHNHNARepairSlice 569 52 12 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage569_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 569 slot = true := by
  by_cases h0 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage569Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage569Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch94_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 94 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage564_checked slot
  · exact depthSixAHNHNARepairPage565_checked slot
  · exact depthSixAHNHNARepairPage566_checked slot
  · exact depthSixAHNHNARepairPage567_checked slot
  · exact depthSixAHNHNARepairPage568_checked slot
  · exact depthSixAHNHNARepairPage569_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
