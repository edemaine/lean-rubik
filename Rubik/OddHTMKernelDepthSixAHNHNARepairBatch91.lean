module

public import Rubik.OddHTMKernelDepthSixAHNHNAFastRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage546Slice0_checked :
    checkDepthSixAHNHNARepairSlice 546 0 47 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage546Slice1_checked :
    checkDepthSixAHNHNARepairSlice 546 47 17 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage546_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 546 slot = true := by
  by_cases h0 : slot.val < 47
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage546Slice0_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage546Slice1_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage547Slice0_checked :
    checkDepthSixAHNHNARepairSlice 547 0 54 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage547Slice1_checked :
    checkDepthSixAHNHNARepairSlice 547 54 9 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage547Slice2_checked :
    checkDepthSixAHNHNARepairSlice 547 63 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage547_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 547 slot = true := by
  by_cases h0 : slot.val < 54
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage547Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage547Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage547Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage548Slice0_checked :
    checkDepthSixAHNHNARepairSlice 548 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage548_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 548 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage548Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage549Slice0_checked :
    checkDepthSixAHNHNARepairSlice 549 0 59 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage549Slice1_checked :
    checkDepthSixAHNHNARepairSlice 549 59 4 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

private theorem depthSixAHNHNARepairPage549Slice2_checked :
    checkDepthSixAHNHNARepairSlice 549 63 1 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage549_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 549 slot = true := by
  by_cases h0 : slot.val < 59
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage549Slice0_checked slot (by omega) (by omega)
  by_cases h1 : slot.val < 63
  · exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage549Slice1_checked slot (by omega) (by omega)
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage549Slice2_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage550Slice0_checked :
    checkDepthSixAHNHNARepairSlice 550 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage550_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 550 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage550Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage551Slice0_checked :
    checkDepthSixAHNHNARepairSlice 551 0 64 = true := by
  rw [← checkFastAHNHNARepairSlice_eq]
  decide +kernel

theorem depthSixAHNHNARepairPage551_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 551 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage551Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch91_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 91 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage546_checked slot
  · exact depthSixAHNHNARepairPage547_checked slot
  · exact depthSixAHNHNARepairPage548_checked slot
  · exact depthSixAHNHNARepairPage549_checked slot
  · exact depthSixAHNHNARepairPage550_checked slot
  · exact depthSixAHNHNARepairPage551_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
