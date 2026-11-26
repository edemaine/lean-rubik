module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage552Slice0_checked :
    checkDepthSixAHNHNARepairSlice 552 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage552_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 552 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage552Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage553Slice0_checked :
    checkDepthSixAHNHNARepairSlice 553 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage553_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 553 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage553Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage554Slice0_checked :
    checkDepthSixAHNHNARepairSlice 554 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage554_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 554 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage554Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage555Slice0_checked :
    checkDepthSixAHNHNARepairSlice 555 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage555_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 555 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage555Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage556Slice0_checked :
    checkDepthSixAHNHNARepairSlice 556 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage556_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 556 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage556Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage557Slice0_checked :
    checkDepthSixAHNHNARepairSlice 557 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage557_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 557 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage557Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch92_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 92 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage552_checked slot
  · exact depthSixAHNHNARepairPage553_checked slot
  · exact depthSixAHNHNARepairPage554_checked slot
  · exact depthSixAHNHNARepairPage555_checked slot
  · exact depthSixAHNHNARepairPage556_checked slot
  · exact depthSixAHNHNARepairPage557_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
