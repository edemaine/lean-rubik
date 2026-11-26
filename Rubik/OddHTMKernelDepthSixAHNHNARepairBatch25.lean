module

public import Rubik.OddHTMKernelDepthSixAHNHNARepairPageData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

private theorem depthSixAHNHNARepairPage150Slice0_checked :
    checkDepthSixAHNHNARepairSlice 150 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage150_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 150 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage150Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage151Slice0_checked :
    checkDepthSixAHNHNARepairSlice 151 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage151_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 151 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage151Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage152Slice0_checked :
    checkDepthSixAHNHNARepairSlice 152 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage152_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 152 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage152Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage153Slice0_checked :
    checkDepthSixAHNHNARepairSlice 153 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage153_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 153 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage153Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage154Slice0_checked :
    checkDepthSixAHNHNARepairSlice 154 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage154_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 154 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage154Slice0_checked slot (by omega) (by omega)

private theorem depthSixAHNHNARepairPage155Slice0_checked :
    checkDepthSixAHNHNARepairSlice 155 0 64 = true := by
  decide +kernel

theorem depthSixAHNHNARepairPage155_checked (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt 155 slot = true := by
  exact checkDepthSixAHNHNARepairSlice_sound depthSixAHNHNARepairPage155Slice0_checked slot (by omega) (by omega)

theorem depthSixAHNHNARepairBatch25_checked (page : Fin 6) (slot : Fin 64) :
    checkDepthSixAHNHNARepairAt ⟨6 * 25 + page.val, by have := page.isLt; omega⟩ slot = true := by
  fin_cases page
  · exact depthSixAHNHNARepairPage150_checked slot
  · exact depthSixAHNHNARepairPage151_checked slot
  · exact depthSixAHNHNARepairPage152_checked slot
  · exact depthSixAHNHNARepairPage153_checked slot
  · exact depthSixAHNHNARepairPage154_checked slot
  · exact depthSixAHNHNARepairPage155_checked slot

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
