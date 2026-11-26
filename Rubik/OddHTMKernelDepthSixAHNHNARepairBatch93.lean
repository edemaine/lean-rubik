module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage558Slice0_checked :
    checkDepthSixAHNHNARepairSlice 558 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage558_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 558 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage558Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage559Slice0_checked :
    checkDepthSixAHNHNARepairSlice 559 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage559_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 559 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage559Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage560Slice0_checked :
    checkDepthSixAHNHNARepairSlice 560 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage560_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 560 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage560Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage561Slice0_checked :
    checkDepthSixAHNHNARepairSlice 561 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage561_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 561 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage561Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage562Slice0_checked :
    checkDepthSixAHNHNARepairSlice 562 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage562_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 562 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage562Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage563Slice0_checked :
    checkDepthSixAHNHNARepairSlice 563 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage563_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 563 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage563Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch93_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 93 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage558_checked slot
  · exact depthSixAHNHNARepairPage559_checked slot
  · exact depthSixAHNHNARepairPage560_checked slot
  · exact depthSixAHNHNARepairPage561_checked slot
  · exact depthSixAHNHNARepairPage562_checked slot
  · exact depthSixAHNHNARepairPage563_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
