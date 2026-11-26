module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage192Slice0_checked :
    checkDepthSixAHNHNARepairSlice 192 0 40 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage192Slice1_checked :
    checkDepthSixAHNHNARepairSlice 192 40 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage192Slice2_checked :
    checkDepthSixAHNHNARepairSlice 192 41 23 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage192_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 192 slot = true := by
  by_cases h0 : slot.val < 40
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage192Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 41
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage192Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage192Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage193Slice0_checked :
    checkDepthSixAHNHNARepairSlice 193 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage193_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 193 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage193Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage194Slice0_checked :
    checkDepthSixAHNHNARepairSlice 194 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage194_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 194 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage194Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage195Slice0_checked :
    checkDepthSixAHNHNARepairSlice 195 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage195_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 195 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage195Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage196Slice0_checked :
    checkDepthSixAHNHNARepairSlice 196 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage196_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 196 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage196Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage197Slice0_checked :
    checkDepthSixAHNHNARepairSlice 197 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage197_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 197 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage197Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch32_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 32 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage192_checked slot
  · exact depthSixAHNHNARepairPage193_checked slot
  · exact depthSixAHNHNARepairPage194_checked slot
  · exact depthSixAHNHNARepairPage195_checked slot
  · exact depthSixAHNHNARepairPage196_checked slot
  · exact depthSixAHNHNARepairPage197_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
