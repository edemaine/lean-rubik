module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage576Slice0_checked :
    checkDepthSixAHNHNARepairSlice 576 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage576_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 576 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage576Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage577Slice0_checked :
    checkDepthSixAHNHNARepairSlice 577 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage577_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 577 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage577Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage578Slice0_checked :
    checkDepthSixAHNHNARepairSlice 578 0 32 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage578Slice1_checked :
    checkDepthSixAHNHNARepairSlice 578 32 19 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage578Slice2_checked :
    checkDepthSixAHNHNARepairSlice 578 51 13 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage578_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 578 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage578Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage578Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage578Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage579Slice0_checked :
    checkDepthSixAHNHNARepairSlice 579 0 24 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage579Slice1_checked :
    checkDepthSixAHNHNARepairSlice 579 24 7 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage579Slice2_checked :
    checkDepthSixAHNHNARepairSlice 579 31 29 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage579Slice3_checked :
    checkDepthSixAHNHNARepairSlice 579 60 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage579_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 579 slot = true := by
  by_cases h0 : slot.val < 24
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage579Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage579Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage579Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage579Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage580Slice0_checked :
    checkDepthSixAHNHNARepairSlice 580 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage580_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 580 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage580Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage581Slice0_checked :
    checkDepthSixAHNHNARepairSlice 581 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage581_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 581 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage581Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch96_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 96 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage576_checked slot
  · exact depthSixAHNHNARepairPage577_checked slot
  · exact depthSixAHNHNARepairPage578_checked slot
  · exact depthSixAHNHNARepairPage579_checked slot
  · exact depthSixAHNHNARepairPage580_checked slot
  · exact depthSixAHNHNARepairPage581_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
