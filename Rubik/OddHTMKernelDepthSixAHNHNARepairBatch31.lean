module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage186Slice0_checked :
    checkDepthSixAHNHNARepairSlice 186 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage186_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 186 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage186Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage187Slice0_checked :
    checkDepthSixAHNHNARepairSlice 187 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage187_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 187 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage187Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage188Slice0_checked :
    checkDepthSixAHNHNARepairSlice 188 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage188_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 188 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage188Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage189Slice0_checked :
    checkDepthSixAHNHNARepairSlice 189 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage189_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 189 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage189Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage190Slice0_checked :
    checkDepthSixAHNHNARepairSlice 190 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage190_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 190 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage190Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage191Slice0_checked :
    checkDepthSixAHNHNARepairSlice 191 0 14 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage191Slice1_checked :
    checkDepthSixAHNHNARepairSlice 191 14 50 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage191_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 191 slot = true := by
  by_cases h0 : slot.val < 14
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage191Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage191Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch31_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 31 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage186_checked slot
  · exact depthSixAHNHNARepairPage187_checked slot
  · exact depthSixAHNHNARepairPage188_checked slot
  · exact depthSixAHNHNARepairPage189_checked slot
  · exact depthSixAHNHNARepairPage190_checked slot
  · exact depthSixAHNHNARepairPage191_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
