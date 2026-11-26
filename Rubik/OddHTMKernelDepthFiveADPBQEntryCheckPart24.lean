module

public import Rubik.OddHTMKernelDepthFiveADPBQEntryData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADPBQEntry120_checked : (depthFiveADPBQEntry 120).check depthFiveADPBQBase = true := by
  decide +kernel

theorem depthFiveADPBQCornerImage120_eq : depthFiveADPBQCornerImage 120 = cornerAdjustmentImages (depthFiveADPBQEntry 120).shift := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
