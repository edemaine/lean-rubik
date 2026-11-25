module

public import Rubik.OddHTMKernelDepthFourADMPCornerPart0
public import Rubik.OddHTMKernelDepthFourADMPCornerPart1
public import Rubik.OddHTMKernelDepthFourADMPCornerPart2
public import Rubik.OddHTMKernelDepthFourADMPCornerPart3
public import Rubik.OddHTMKernelDepthFourADMPCornerPart4
public import Rubik.OddHTMKernelDepthFourADMPCornerPart5
public import Rubik.OddHTMKernelDepthFourADMPCornerPart6
public import Rubik.OddHTMKernelDepthFourADMPCornerPart7
public import Rubik.OddHTMKernelDepthFourADMPCornerPart8
public import Rubik.OddHTMKernelDepthFourADMPCornerPart9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFourADMPRouteBlocks_checked (b : Fin 80) :
    ∃ data, checkDepthFourRoute depthFourADMPAxis depthFourADMPAdjustment depthFourADMPRows b data = true := by
  obtain ⟨i, hi⟩ := b
  interval_cases i
  · exact ⟨_, depthFourADMPRouteBlock0_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock1_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock2_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock3_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock4_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock5_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock6_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock7_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock8_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock9_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock10_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock11_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock12_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock13_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock14_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock15_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock16_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock17_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock18_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock19_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock20_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock21_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock22_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock23_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock24_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock25_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock26_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock27_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock28_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock29_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock30_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock31_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock32_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock33_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock34_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock35_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock36_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock37_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock38_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock39_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock40_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock41_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock42_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock43_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock44_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock45_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock46_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock47_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock48_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock49_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock50_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock51_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock52_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock53_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock54_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock55_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock56_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock57_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock58_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock59_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock60_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock61_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock62_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock63_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock64_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock65_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock66_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock67_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock68_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock69_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock70_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock71_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock72_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock73_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock74_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock75_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock76_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock77_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock78_checked⟩
  · exact ⟨_, depthFourADMPRouteBlock79_checked⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
