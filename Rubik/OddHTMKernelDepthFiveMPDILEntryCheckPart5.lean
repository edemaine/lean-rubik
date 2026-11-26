module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry25_checked : (depthFiveMPDILEntry 25).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage25_eq : depthFiveMPDILCornerImage 25 = cornerAdjustmentImages (depthFiveMPDILEntry 25).shift := by
  decide +kernel

theorem depthFiveMPDILEntry26_checked : (depthFiveMPDILEntry 26).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage26_eq : depthFiveMPDILCornerImage 26 = cornerAdjustmentImages (depthFiveMPDILEntry 26).shift := by
  decide +kernel

theorem depthFiveMPDILEntry27_checked : (depthFiveMPDILEntry 27).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage27_eq : depthFiveMPDILCornerImage 27 = cornerAdjustmentImages (depthFiveMPDILEntry 27).shift := by
  decide +kernel

theorem depthFiveMPDILEntry28_checked : (depthFiveMPDILEntry 28).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage28_eq : depthFiveMPDILCornerImage 28 = cornerAdjustmentImages (depthFiveMPDILEntry 28).shift := by
  decide +kernel

theorem depthFiveMPDILEntry29_checked : (depthFiveMPDILEntry 29).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage29_eq : depthFiveMPDILCornerImage 29 = cornerAdjustmentImages (depthFiveMPDILEntry 29).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
