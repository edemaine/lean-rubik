module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage618Slice0_checked :
    checkDepthSixAHNHNARepairSlice 618 0 57 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage618Slice1_checked :
    checkDepthSixAHNHNARepairSlice 618 57 7 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage618_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 618 slot = true := by
  by_cases h0 : slot.val < 57
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage618Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage618Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage619Slice0_checked :
    checkDepthSixAHNHNARepairSlice 619 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage619_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 619 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage619Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage620Slice0_checked :
    checkDepthSixAHNHNARepairSlice 620 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage620_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 620 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage620Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage621Slice0_checked :
    checkDepthSixAHNHNARepairSlice 621 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage621_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 621 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage621Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage622Slice0_checked :
    checkDepthSixAHNHNARepairSlice 622 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage622_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 622 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage622Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage623Slice0_checked :
    checkDepthSixAHNHNARepairSlice 623 0 49 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage623Slice1_checked :
    checkDepthSixAHNHNARepairSlice 623 49 15 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage623_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 623 slot = true := by
  by_cases h0 : slot.val < 49
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage623Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage623Slice1_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch103_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 103 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage618_checked slot
  · exact depthSixAHNHNARepairPage619_checked slot
  · exact depthSixAHNHNARepairPage620_checked slot
  · exact depthSixAHNHNARepairPage621_checked slot
  · exact depthSixAHNHNARepairPage622_checked slot
  · exact depthSixAHNHNARepairPage623_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
