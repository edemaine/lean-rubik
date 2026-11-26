module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry20_checked : (depthFiveMPDILEntry 20).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage20_eq : depthFiveMPDILCornerImage 20 = cornerAdjustmentImages (depthFiveMPDILEntry 20).shift := by
  decide +kernel

theorem depthFiveMPDILEntry21_checked : (depthFiveMPDILEntry 21).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage21_eq : depthFiveMPDILCornerImage 21 = cornerAdjustmentImages (depthFiveMPDILEntry 21).shift := by
  decide +kernel

theorem depthFiveMPDILEntry22_checked : (depthFiveMPDILEntry 22).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage22_eq : depthFiveMPDILCornerImage 22 = cornerAdjustmentImages (depthFiveMPDILEntry 22).shift := by
  decide +kernel

theorem depthFiveMPDILEntry23_checked : (depthFiveMPDILEntry 23).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage23_eq : depthFiveMPDILCornerImage 23 = cornerAdjustmentImages (depthFiveMPDILEntry 23).shift := by
  decide +kernel

theorem depthFiveMPDILEntry24_checked : (depthFiveMPDILEntry 24).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage24_eq : depthFiveMPDILCornerImage 24 = cornerAdjustmentImages (depthFiveMPDILEntry 24).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
