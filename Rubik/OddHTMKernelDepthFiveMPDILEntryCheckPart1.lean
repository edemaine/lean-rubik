module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry5_checked : (depthFiveMPDILEntry 5).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage5_eq : depthFiveMPDILCornerImage 5 = cornerAdjustmentImages (depthFiveMPDILEntry 5).shift := by
  decide +kernel

theorem depthFiveMPDILEntry6_checked : (depthFiveMPDILEntry 6).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage6_eq : depthFiveMPDILCornerImage 6 = cornerAdjustmentImages (depthFiveMPDILEntry 6).shift := by
  decide +kernel

theorem depthFiveMPDILEntry7_checked : (depthFiveMPDILEntry 7).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage7_eq : depthFiveMPDILCornerImage 7 = cornerAdjustmentImages (depthFiveMPDILEntry 7).shift := by
  decide +kernel

theorem depthFiveMPDILEntry8_checked : (depthFiveMPDILEntry 8).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage8_eq : depthFiveMPDILCornerImage 8 = cornerAdjustmentImages (depthFiveMPDILEntry 8).shift := by
  decide +kernel

theorem depthFiveMPDILEntry9_checked : (depthFiveMPDILEntry 9).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage9_eq : depthFiveMPDILCornerImage 9 = cornerAdjustmentImages (depthFiveMPDILEntry 9).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
