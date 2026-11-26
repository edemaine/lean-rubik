module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry35_checked : (depthFiveMPDILEntry 35).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage35_eq : depthFiveMPDILCornerImage 35 = cornerAdjustmentImages (depthFiveMPDILEntry 35).shift := by
  decide +kernel

theorem depthFiveMPDILEntry36_checked : (depthFiveMPDILEntry 36).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage36_eq : depthFiveMPDILCornerImage 36 = cornerAdjustmentImages (depthFiveMPDILEntry 36).shift := by
  decide +kernel

theorem depthFiveMPDILEntry37_checked : (depthFiveMPDILEntry 37).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage37_eq : depthFiveMPDILCornerImage 37 = cornerAdjustmentImages (depthFiveMPDILEntry 37).shift := by
  decide +kernel

theorem depthFiveMPDILEntry38_checked : (depthFiveMPDILEntry 38).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage38_eq : depthFiveMPDILCornerImage 38 = cornerAdjustmentImages (depthFiveMPDILEntry 38).shift := by
  decide +kernel

theorem depthFiveMPDILEntry39_checked : (depthFiveMPDILEntry 39).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage39_eq : depthFiveMPDILCornerImage 39 = cornerAdjustmentImages (depthFiveMPDILEntry 39).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
