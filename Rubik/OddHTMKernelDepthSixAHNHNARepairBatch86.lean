module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage516Slice0_checked :
    checkDepthSixAHNHNARepairSlice 516 0 32 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage516Slice1_checked :
    checkDepthSixAHNHNARepairSlice 516 32 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage516Slice2_checked :
    checkDepthSixAHNHNARepairSlice 516 37 5 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage516Slice3_checked :
    checkDepthSixAHNHNARepairSlice 516 42 4 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage516Slice4_checked :
    checkDepthSixAHNHNARepairSlice 516 46 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage516Slice5_checked :
    checkDepthSixAHNHNARepairSlice 516 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage516_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 516 slot = true := by
  by_cases h0 : slot.val < 32
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 37
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 42
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice2_checked slot (by omega) (by omega)
  by_cases h3 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice3_checked slot (by omega) (by omega)
  by_cases h4 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice4_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage516Slice5_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage517Slice0_checked :
    checkDepthSixAHNHNARepairSlice 517 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage517_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 517 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage517Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage518Slice0_checked :
    checkDepthSixAHNHNARepairSlice 518 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage518_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 518 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage518Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage519Slice0_checked :
    checkDepthSixAHNHNARepairSlice 519 0 45 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage519Slice1_checked :
    checkDepthSixAHNHNARepairSlice 519 45 19 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage519_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 519 slot = true := by
  by_cases h0 : slot.val < 45
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage519Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage519Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage520Slice0_checked :
    checkDepthSixAHNHNARepairSlice 520 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage520_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 520 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage520Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage521Slice0_checked :
    checkDepthSixAHNHNARepairSlice 521 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage521_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 521 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage521Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch86_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 86 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage516_checked slot
  · exact depthSixAHNHNARepairPage517_checked slot
  · exact depthSixAHNHNARepairPage518_checked slot
  · exact depthSixAHNHNARepairPage519_checked slot
  · exact depthSixAHNHNARepairPage520_checked slot
  · exact depthSixAHNHNARepairPage521_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
