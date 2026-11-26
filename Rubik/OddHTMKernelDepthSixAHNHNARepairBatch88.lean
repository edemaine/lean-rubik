module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage528Slice0_checked :
    checkDepthSixAHNHNARepairSlice 528 0 35 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage528Slice1_checked :
    checkDepthSixAHNHNARepairSlice 528 35 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage528Slice2_checked :
    checkDepthSixAHNHNARepairSlice 528 36 10 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage528Slice3_checked :
    checkDepthSixAHNHNARepairSlice 528 46 18 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage528_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 528 slot = true := by
  by_cases h0 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage528Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 36
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage528Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage528Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage528Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage529Slice0_checked :
    checkDepthSixAHNHNARepairSlice 529 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage529_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 529 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage529Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage530Slice0_checked :
    checkDepthSixAHNHNARepairSlice 530 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage530_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 530 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage530Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage531Slice0_checked :
    checkDepthSixAHNHNARepairSlice 531 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage531_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 531 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage531Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage532Slice0_checked :
    checkDepthSixAHNHNARepairSlice 532 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage532_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 532 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage532Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage533Slice0_checked :
    checkDepthSixAHNHNARepairSlice 533 0 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage533Slice1_checked :
    checkDepthSixAHNHNARepairSlice 533 1 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage533Slice2_checked :
    checkDepthSixAHNHNARepairSlice 533 2 62 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage533_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 533 slot = true := by
  by_cases h0 : slot.val < 1
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage533Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 2
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage533Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage533Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch88_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 88 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage528_checked slot
  · exact depthSixAHNHNARepairPage529_checked slot
  · exact depthSixAHNHNARepairPage530_checked slot
  · exact depthSixAHNHNARepairPage531_checked slot
  · exact depthSixAHNHNARepairPage532_checked slot
  · exact depthSixAHNHNARepairPage533_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
