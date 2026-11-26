module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage198Slice0_checked :
    checkDepthSixAHNHNARepairSlice 198 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage198_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 198 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage198Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage199Slice0_checked :
    checkDepthSixAHNHNARepairSlice 199 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage199_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 199 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage199Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage200Slice0_checked :
    checkDepthSixAHNHNARepairSlice 200 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage200_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 200 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage200Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage201Slice0_checked :
    checkDepthSixAHNHNARepairSlice 201 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage201_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 201 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage201Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage202Slice0_checked :
    checkDepthSixAHNHNARepairSlice 202 0 53 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage202Slice1_checked :
    checkDepthSixAHNHNARepairSlice 202 53 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage202Slice2_checked :
    checkDepthSixAHNHNARepairSlice 202 61 3 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage202_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 202 slot = true := by
  by_cases h0 : slot.val < 53
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage202Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 61
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage202Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage202Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage203Slice0_checked :
    checkDepthSixAHNHNARepairSlice 203 0 44 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage203Slice1_checked :
    checkDepthSixAHNHNARepairSlice 203 44 20 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage203_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 203 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage203Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage203Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch33_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 33 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage198_checked slot
  · exact depthSixAHNHNARepairPage199_checked slot
  · exact depthSixAHNHNARepairPage200_checked slot
  · exact depthSixAHNHNARepairPage201_checked slot
  · exact depthSixAHNHNARepairPage202_checked slot
  · exact depthSixAHNHNARepairPage203_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
