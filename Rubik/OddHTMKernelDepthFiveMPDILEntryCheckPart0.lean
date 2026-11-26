module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry0_checked : (depthFiveMPDILEntry 0).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage0_eq : depthFiveMPDILCornerImage 0 = cornerAdjustmentImages (depthFiveMPDILEntry 0).shift := by
  decide +kernel

theorem depthFiveMPDILEntry1_checked : (depthFiveMPDILEntry 1).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage1_eq : depthFiveMPDILCornerImage 1 = cornerAdjustmentImages (depthFiveMPDILEntry 1).shift := by
  decide +kernel

theorem depthFiveMPDILEntry2_checked : (depthFiveMPDILEntry 2).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage2_eq : depthFiveMPDILCornerImage 2 = cornerAdjustmentImages (depthFiveMPDILEntry 2).shift := by
  decide +kernel

theorem depthFiveMPDILEntry3_checked : (depthFiveMPDILEntry 3).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage3_eq : depthFiveMPDILCornerImage 3 = cornerAdjustmentImages (depthFiveMPDILEntry 3).shift := by
  decide +kernel

theorem depthFiveMPDILEntry4_checked : (depthFiveMPDILEntry 4).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage4_eq : depthFiveMPDILCornerImage 4 = cornerAdjustmentImages (depthFiveMPDILEntry 4).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
