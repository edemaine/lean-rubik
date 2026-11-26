module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage390Slice0_checked :
    checkDepthSixAHNHNARepairSlice 390 0 26 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage390Slice1_checked :
    checkDepthSixAHNHNARepairSlice 390 26 16 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage390Slice2_checked :
    checkDepthSixAHNHNARepairSlice 390 42 9 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage390Slice3_checked :
    checkDepthSixAHNHNARepairSlice 390 51 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage390Slice4_checked :
    checkDepthSixAHNHNARepairSlice 390 52 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage390Slice5_checked :
    checkDepthSixAHNHNARepairSlice 390 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage390_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 390 slot = true := by
  by_cases h0 : slot.val < 26
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 51
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 52
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage390Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage391Slice0_checked :
    checkDepthSixAHNHNARepairSlice 391 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage391Slice1_checked :
    checkDepthSixAHNHNARepairSlice 391 31 33 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage391_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 391 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage391Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage391Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage392Slice0_checked :
    checkDepthSixAHNHNARepairSlice 392 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage392_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 392 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage392Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage393Slice0_checked :
    checkDepthSixAHNHNARepairSlice 393 0 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage393Slice1_checked :
    checkDepthSixAHNHNARepairSlice 393 4 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage393Slice2_checked :
    checkDepthSixAHNHNARepairSlice 393 5 43 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage393Slice3_checked :
    checkDepthSixAHNHNARepairSlice 393 48 16 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage393_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 393 slot = true := by
  by_cases h0 : slot.val < 4
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage393Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 5
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage393Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 48
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage393Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage393Slice3_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage394Slice0_checked :
    checkDepthSixAHNHNARepairSlice 394 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage394_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 394 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage394Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage395Slice0_checked :
    checkDepthSixAHNHNARepairSlice 395 0 63 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage395Slice1_checked :
    checkDepthSixAHNHNARepairSlice 395 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage395_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 395 slot = true := by
  by_cases h0 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage395Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage395Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch65_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 65 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage390_checked slot
  · exact depthSixAHNHNARepairPage391_checked slot
  · exact depthSixAHNHNARepairPage392_checked slot
  · exact depthSixAHNHNARepairPage393_checked slot
  · exact depthSixAHNHNARepairPage394_checked slot
  · exact depthSixAHNHNARepairPage395_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
