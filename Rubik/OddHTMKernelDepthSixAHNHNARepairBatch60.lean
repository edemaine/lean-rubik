module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage360Slice0_checked :
    checkDepthSixAHNHNARepairSlice 360 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage360_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 360 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage360Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage361Slice0_checked :
    checkDepthSixAHNHNARepairSlice 361 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage361_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 361 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage361Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage362Slice0_checked :
    checkDepthSixAHNHNARepairSlice 362 0 60 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage362Slice1_checked :
    checkDepthSixAHNHNARepairSlice 362 60 4 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage362_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 362 slot = true := by
  by_cases h0 : slot.val < 60
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage362Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage362Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage363Slice0_checked :
    checkDepthSixAHNHNARepairSlice 363 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage363_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 363 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage363Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage364Slice0_checked :
    checkDepthSixAHNHNARepairSlice 364 0 62 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage364Slice1_checked :
    checkDepthSixAHNHNARepairSlice 364 62 2 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage364_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 364 slot = true := by
  by_cases h0 : slot.val < 62
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage364Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage364Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage365Slice0_checked :
    checkDepthSixAHNHNARepairSlice 365 0 35 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage365Slice1_checked :
    checkDepthSixAHNHNARepairSlice 365 35 29 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage365_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 365 slot = true := by
  by_cases h0 : slot.val < 35
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage365Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage365Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch60_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 60 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage360_checked slot
  · exact depthSixAHNHNARepairPage361_checked slot
  · exact depthSixAHNHNARepairPage362_checked slot
  · exact depthSixAHNHNARepairPage363_checked slot
  · exact depthSixAHNHNARepairPage364_checked slot
  · exact depthSixAHNHNARepairPage365_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
