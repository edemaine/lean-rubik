module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage216Slice0_checked :
    checkDepthSixAHNHNARepairSlice 216 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage216_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 216 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage216Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage217Slice0_checked :
    checkDepthSixAHNHNARepairSlice 217 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage217_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 217 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage217Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage218Slice0_checked :
    checkDepthSixAHNHNARepairSlice 218 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage218_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 218 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage218Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage219Slice0_checked :
    checkDepthSixAHNHNARepairSlice 219 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage219_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 219 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage219Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage220Slice0_checked :
    checkDepthSixAHNHNARepairSlice 220 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage220_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 220 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage220Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage221Slice0_checked :
    checkDepthSixAHNHNARepairSlice 221 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage221_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 221 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage221Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch36_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 36 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage216_checked slot
  · exact depthSixAHNHNARepairPage217_checked slot
  · exact depthSixAHNHNARepairPage218_checked slot
  · exact depthSixAHNHNARepairPage219_checked slot
  · exact depthSixAHNHNARepairPage220_checked slot
  · exact depthSixAHNHNARepairPage221_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
