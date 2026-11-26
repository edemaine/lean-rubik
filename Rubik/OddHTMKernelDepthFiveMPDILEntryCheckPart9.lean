module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry45_checked : (depthFiveMPDILEntry 45).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage45_eq : depthFiveMPDILCornerImage 45 = cornerAdjustmentImages (depthFiveMPDILEntry 45).shift := by
  decide +kernel

theorem depthFiveMPDILEntry46_checked : (depthFiveMPDILEntry 46).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage46_eq : depthFiveMPDILCornerImage 46 = cornerAdjustmentImages (depthFiveMPDILEntry 46).shift := by
  decide +kernel

theorem depthFiveMPDILEntry47_checked : (depthFiveMPDILEntry 47).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage47_eq : depthFiveMPDILCornerImage 47 = cornerAdjustmentImages (depthFiveMPDILEntry 47).shift := by
  decide +kernel

theorem depthFiveMPDILEntry48_checked : (depthFiveMPDILEntry 48).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage48_eq : depthFiveMPDILCornerImage 48 = cornerAdjustmentImages (depthFiveMPDILEntry 48).shift := by
  decide +kernel

theorem depthFiveMPDILEntry49_checked : (depthFiveMPDILEntry 49).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage49_eq : depthFiveMPDILCornerImage 49 = cornerAdjustmentImages (depthFiveMPDILEntry 49).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
