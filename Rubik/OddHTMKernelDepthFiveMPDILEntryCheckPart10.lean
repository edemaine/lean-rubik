module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry50_checked : (depthFiveMPDILEntry 50).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage50_eq : depthFiveMPDILCornerImage 50 = cornerAdjustmentImages (depthFiveMPDILEntry 50).shift := by
  decide +kernel

theorem depthFiveMPDILEntry51_checked : (depthFiveMPDILEntry 51).check depthFiveMPDILBase = true := by
  decide +kernel

theorem depthFiveMPDILCornerImage51_eq : depthFiveMPDILCornerImage 51 = cornerAdjustmentImages (depthFiveMPDILEntry 51).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
