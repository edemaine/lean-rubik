module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry10_checked : (depthFiveMPDILEntry 10).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage10_eq : depthFiveMPDILCornerImage 10 = cornerAdjustmentImages (depthFiveMPDILEntry 10).shift := by
  decide +kernel

theorem depthFiveMPDILEntry11_checked : (depthFiveMPDILEntry 11).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage11_eq : depthFiveMPDILCornerImage 11 = cornerAdjustmentImages (depthFiveMPDILEntry 11).shift := by
  decide +kernel

theorem depthFiveMPDILEntry12_checked : (depthFiveMPDILEntry 12).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage12_eq : depthFiveMPDILCornerImage 12 = cornerAdjustmentImages (depthFiveMPDILEntry 12).shift := by
  decide +kernel

theorem depthFiveMPDILEntry13_checked : (depthFiveMPDILEntry 13).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage13_eq : depthFiveMPDILCornerImage 13 = cornerAdjustmentImages (depthFiveMPDILEntry 13).shift := by
  decide +kernel

theorem depthFiveMPDILEntry14_checked : (depthFiveMPDILEntry 14).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage14_eq : depthFiveMPDILCornerImage 14 = cornerAdjustmentImages (depthFiveMPDILEntry 14).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
