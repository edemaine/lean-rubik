module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage594Slice0_checked :
    checkDepthSixAHNHNARepairSlice 594 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage594_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 594 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage594Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage595Slice0_checked :
    checkDepthSixAHNHNARepairSlice 595 0 38 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage595Slice1_checked :
    checkDepthSixAHNHNARepairSlice 595 38 26 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage595_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 595 slot = true := by
  by_cases h0 : slot.val < 38
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage595Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage595Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage596Slice0_checked :
    checkDepthSixAHNHNARepairSlice 596 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage596_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 596 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage596Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage597Slice0_checked :
    checkDepthSixAHNHNARepairSlice 597 0 44 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage597Slice1_checked :
    checkDepthSixAHNHNARepairSlice 597 44 20 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage597_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 597 slot = true := by
  by_cases h0 : slot.val < 44
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage597Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage597Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage598Slice0_checked :
    checkDepthSixAHNHNARepairSlice 598 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage598_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 598 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage598Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage599Slice0_checked :
    checkDepthSixAHNHNARepairSlice 599 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage599_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 599 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage599Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch99_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 99 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage594_checked slot
  · exact depthSixAHNHNARepairPage595_checked slot
  · exact depthSixAHNHNARepairPage596_checked slot
  · exact depthSixAHNHNARepairPage597_checked slot
  · exact depthSixAHNHNARepairPage598_checked slot
  · exact depthSixAHNHNARepairPage599_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
