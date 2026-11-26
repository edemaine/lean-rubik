module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage522Slice0_checked :
    checkDepthSixAHNHNARepairSlice 522 0 51 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage522Slice1_checked :
    checkDepthSixAHNHNARepairSlice 522 51 7 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage522Slice2_checked :
    checkDepthSixAHNHNARepairSlice 522 58 2 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage522Slice3_checked :
    checkDepthSixAHNHNARepairSlice 522 60 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage522_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 522 slot = true := by
  by_cases h0 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage522Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 58
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage522Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage522Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage522Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage523Slice0_checked :
    checkDepthSixAHNHNARepairSlice 523 0 22 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage523Slice1_checked :
    checkDepthSixAHNHNARepairSlice 523 22 22 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage523Slice2_checked :
    checkDepthSixAHNHNARepairSlice 523 44 20 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage523_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 523 slot = true := by
  by_cases h0 : slot.val < 22
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage523Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage523Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage523Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage524Slice0_checked :
    checkDepthSixAHNHNARepairSlice 524 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage524_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 524 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage524Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage525Slice0_checked :
    checkDepthSixAHNHNARepairSlice 525 0 30 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage525Slice1_checked :
    checkDepthSixAHNHNARepairSlice 525 30 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage525Slice2_checked :
    checkDepthSixAHNHNARepairSlice 525 31 14 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage525Slice3_checked :
    checkDepthSixAHNHNARepairSlice 525 45 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage525Slice4_checked :
    checkDepthSixAHNHNARepairSlice 525 46 18 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage525_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 525 slot = true := by
  by_cases h0 : slot.val < 30
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage525Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage525Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage525Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage525Slice3_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage525Slice4_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage526Slice0_checked :
    checkDepthSixAHNHNARepairSlice 526 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage526_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 526 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage526Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage527Slice0_checked :
    checkDepthSixAHNHNARepairSlice 527 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage527_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 527 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage527Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch87_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 87 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage522_checked slot
  · exact depthSixAHNHNARepairPage523_checked slot
  · exact depthSixAHNHNARepairPage524_checked slot
  · exact depthSixAHNHNARepairPage525_checked slot
  · exact depthSixAHNHNARepairPage526_checked slot
  · exact depthSixAHNHNARepairPage527_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
