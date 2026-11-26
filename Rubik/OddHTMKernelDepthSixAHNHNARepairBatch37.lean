module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage222Slice0_checked :
    checkDepthSixAHNHNARepairSlice 222 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage222_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 222 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage222Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage223Slice0_checked :
    checkDepthSixAHNHNARepairSlice 223 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage223_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 223 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage223Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage224Slice0_checked :
    checkDepthSixAHNHNARepairSlice 224 0 8 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage224Slice1_checked :
    checkDepthSixAHNHNARepairSlice 224 8 56 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage224_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 224 slot = true := by
  by_cases h0 : slot.val < 8
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage224Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage224Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage225Slice0_checked :
    checkDepthSixAHNHNARepairSlice 225 0 46 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage225Slice1_checked :
    checkDepthSixAHNHNARepairSlice 225 46 18 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage225_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 225 slot = true := by
  by_cases h0 : slot.val < 46
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage225Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage225Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage226Slice0_checked :
    checkDepthSixAHNHNARepairSlice 226 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage226_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 226 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage226Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage227Slice0_checked :
    checkDepthSixAHNHNARepairSlice 227 0 11 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage227Slice1_checked :
    checkDepthSixAHNHNARepairSlice 227 11 1 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage227Slice2_checked :
    checkDepthSixAHNHNARepairSlice 227 12 35 = true := by
  decide +kernel

private theorem depthSixAHNHNARepairPage227Slice3_checked :
    checkDepthSixAHNHNARepairSlice 227 47 17 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage227_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 227 slot = true := by
  by_cases h0 : slot.val < 11
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage227Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 12
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage227Slice1_checked slot (by omega) (by omega)
  by_cases h2 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage227Slice2_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage227Slice3_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch37_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 37 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage222_checked slot
  · exact depthSixAHNHNARepairPage223_checked slot
  · exact depthSixAHNHNARepairPage224_checked slot
  · exact depthSixAHNHNARepairPage225_checked slot
  · exact depthSixAHNHNARepairPage226_checked slot
  · exact depthSixAHNHNARepairPage227_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
