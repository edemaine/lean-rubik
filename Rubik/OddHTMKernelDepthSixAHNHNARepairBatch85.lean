module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage510Slice0_checked :
    checkDepthSixAHNHNARepairSlice 510 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage510_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 510 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage510Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage511Slice0_checked :
    checkDepthSixAHNHNARepairSlice 511 0 63 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage511Slice1_checked :
    checkDepthSixAHNHNARepairSlice 511 63 1 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage511_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 511 slot = true := by
  by_cases h0 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage511Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage511Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage512Slice0_checked :
    checkDepthSixAHNHNARepairSlice 512 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage512Slice1_checked :
    checkDepthSixAHNHNARepairSlice 512 31 18 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage512Slice2_checked :
    checkDepthSixAHNHNARepairSlice 512 49 15 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage512_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 512 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage512Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage512Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage512Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage513Slice0_checked :
    checkDepthSixAHNHNARepairSlice 513 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage513_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 513 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage513Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage514Slice0_checked :
    checkDepthSixAHNHNARepairSlice 514 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage514_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 514 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage514Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage515Slice0_checked :
    checkDepthSixAHNHNARepairSlice 515 0 31 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage515Slice1_checked :
    checkDepthSixAHNHNARepairSlice 515 31 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage515Slice2_checked :
    checkDepthSixAHNHNARepairSlice 515 32 32 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage515_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 515 slot = true := by
  by_cases h0 : slot.val < 31
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage515Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage515Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage515Slice2_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch85_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 85 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage510_checked slot
  · exact depthSixAHNHNARepairPage511_checked slot
  · exact depthSixAHNHNARepairPage512_checked slot
  · exact depthSixAHNHNARepairPage513_checked slot
  · exact depthSixAHNHNARepairPage514_checked slot
  · exact depthSixAHNHNARepairPage515_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
