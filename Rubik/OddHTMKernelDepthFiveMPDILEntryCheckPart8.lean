module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry40_checked : (depthFiveMPDILEntry 40).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage40_eq : depthFiveMPDILCornerImage 40 = cornerAdjustmentImages (depthFiveMPDILEntry 40).shift := by
  decide +kernel

theorem depthFiveMPDILEntry41_checked : (depthFiveMPDILEntry 41).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage41_eq : depthFiveMPDILCornerImage 41 = cornerAdjustmentImages (depthFiveMPDILEntry 41).shift := by
  decide +kernel

theorem depthFiveMPDILEntry42_checked : (depthFiveMPDILEntry 42).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage42_eq : depthFiveMPDILCornerImage 42 = cornerAdjustmentImages (depthFiveMPDILEntry 42).shift := by
  decide +kernel

theorem depthFiveMPDILEntry43_checked : (depthFiveMPDILEntry 43).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage43_eq : depthFiveMPDILCornerImage 43 = cornerAdjustmentImages (depthFiveMPDILEntry 43).shift := by
  decide +kernel

theorem depthFiveMPDILEntry44_checked : (depthFiveMPDILEntry 44).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage44_eq : depthFiveMPDILCornerImage 44 = cornerAdjustmentImages (depthFiveMPDILEntry 44).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
