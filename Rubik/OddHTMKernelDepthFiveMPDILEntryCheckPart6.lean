module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry30_checked : (depthFiveMPDILEntry 30).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage30_eq : depthFiveMPDILCornerImage 30 = cornerAdjustmentImages (depthFiveMPDILEntry 30).shift := by
  decide +kernel

theorem depthFiveMPDILEntry31_checked : (depthFiveMPDILEntry 31).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage31_eq : depthFiveMPDILCornerImage 31 = cornerAdjustmentImages (depthFiveMPDILEntry 31).shift := by
  decide +kernel

theorem depthFiveMPDILEntry32_checked : (depthFiveMPDILEntry 32).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage32_eq : depthFiveMPDILCornerImage 32 = cornerAdjustmentImages (depthFiveMPDILEntry 32).shift := by
  decide +kernel

theorem depthFiveMPDILEntry33_checked : (depthFiveMPDILEntry 33).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage33_eq : depthFiveMPDILCornerImage 33 = cornerAdjustmentImages (depthFiveMPDILEntry 33).shift := by
  decide +kernel

theorem depthFiveMPDILEntry34_checked : (depthFiveMPDILEntry 34).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage34_eq : depthFiveMPDILCornerImage 34 = cornerAdjustmentImages (depthFiveMPDILEntry 34).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
