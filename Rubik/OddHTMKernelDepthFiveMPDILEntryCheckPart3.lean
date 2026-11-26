module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry15_checked : (depthFiveMPDILEntry 15).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage15_eq : depthFiveMPDILCornerImage 15 = cornerAdjustmentImages (depthFiveMPDILEntry 15).shift := by
  decide +kernel

theorem depthFiveMPDILEntry16_checked : (depthFiveMPDILEntry 16).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage16_eq : depthFiveMPDILCornerImage 16 = cornerAdjustmentImages (depthFiveMPDILEntry 16).shift := by
  decide +kernel

theorem depthFiveMPDILEntry17_checked : (depthFiveMPDILEntry 17).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage17_eq : depthFiveMPDILCornerImage 17 = cornerAdjustmentImages (depthFiveMPDILEntry 17).shift := by
  decide +kernel

theorem depthFiveMPDILEntry18_checked : (depthFiveMPDILEntry 18).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage18_eq : depthFiveMPDILCornerImage 18 = cornerAdjustmentImages (depthFiveMPDILEntry 18).shift := by
  decide +kernel

theorem depthFiveMPDILEntry19_checked : (depthFiveMPDILEntry 19).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage19_eq : depthFiveMPDILCornerImage 19 = cornerAdjustmentImages (depthFiveMPDILEntry 19).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
