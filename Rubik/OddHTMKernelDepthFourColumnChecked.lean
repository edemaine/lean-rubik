module

public import Rubik.OddHTMKernelDepthFourColumnCheckedPart0
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart1
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart2
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart3
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart4
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart5
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart6
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart7
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart8
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart9
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart10
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart11
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart12
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart13
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart14
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart15
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart16
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart17
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart18
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart19
public import Rubik.OddHTMKernelDepthFourColumnCheckedPart20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

attribute [local irreducible] phase17ColumnLayer16

def depthFourColumnBlocks : Vector DepthFourColumnBlock 84 := #v[
  depthFourColumnBlock0, depthFourColumnBlock1, depthFourColumnBlock2, depthFourColumnBlock3, depthFourColumnBlock4, depthFourColumnBlock5,
  depthFourColumnBlock6, depthFourColumnBlock7, depthFourColumnBlock8, depthFourColumnBlock9, depthFourColumnBlock10, depthFourColumnBlock11,
  depthFourColumnBlock12, depthFourColumnBlock13, depthFourColumnBlock14, depthFourColumnBlock15, depthFourColumnBlock16, depthFourColumnBlock17,
  depthFourColumnBlock18, depthFourColumnBlock19, depthFourColumnBlock20, depthFourColumnBlock21, depthFourColumnBlock22, depthFourColumnBlock23,
  depthFourColumnBlock24, depthFourColumnBlock25, depthFourColumnBlock26, depthFourColumnBlock27, depthFourColumnBlock28, depthFourColumnBlock29,
  depthFourColumnBlock30, depthFourColumnBlock31, depthFourColumnBlock32, depthFourColumnBlock33, depthFourColumnBlock34, depthFourColumnBlock35,
  depthFourColumnBlock36, depthFourColumnBlock37, depthFourColumnBlock38, depthFourColumnBlock39, depthFourColumnBlock40, depthFourColumnBlock41,
  depthFourColumnBlock42, depthFourColumnBlock43, depthFourColumnBlock44, depthFourColumnBlock45, depthFourColumnBlock46, depthFourColumnBlock47,
  depthFourColumnBlock48, depthFourColumnBlock49, depthFourColumnBlock50, depthFourColumnBlock51, depthFourColumnBlock52, depthFourColumnBlock53,
  depthFourColumnBlock54, depthFourColumnBlock55, depthFourColumnBlock56, depthFourColumnBlock57, depthFourColumnBlock58, depthFourColumnBlock59,
  depthFourColumnBlock60, depthFourColumnBlock61, depthFourColumnBlock62, depthFourColumnBlock63, depthFourColumnBlock64, depthFourColumnBlock65,
  depthFourColumnBlock66, depthFourColumnBlock67, depthFourColumnBlock68, depthFourColumnBlock69, depthFourColumnBlock70, depthFourColumnBlock71,
  depthFourColumnBlock72, depthFourColumnBlock73, depthFourColumnBlock74, depthFourColumnBlock75, depthFourColumnBlock76, depthFourColumnBlock77,
  depthFourColumnBlock78, depthFourColumnBlock79, depthFourColumnBlock80, depthFourColumnBlock81, depthFourColumnBlock82, depthFourColumnBlock83
]

private theorem depthFourColumnBlocks_checked (b : Fin 84) :
    checkDepthFourColumnBlock phase17ColumnLayer16 b depthFourColumnBlocks[b.val] = true := by
  fin_cases b
  · exact depthFourColumnBlock0_checked
  · exact depthFourColumnBlock1_checked
  · exact depthFourColumnBlock2_checked
  · exact depthFourColumnBlock3_checked
  · exact depthFourColumnBlock4_checked
  · exact depthFourColumnBlock5_checked
  · exact depthFourColumnBlock6_checked
  · exact depthFourColumnBlock7_checked
  · exact depthFourColumnBlock8_checked
  · exact depthFourColumnBlock9_checked
  · exact depthFourColumnBlock10_checked
  · exact depthFourColumnBlock11_checked
  · exact depthFourColumnBlock12_checked
  · exact depthFourColumnBlock13_checked
  · exact depthFourColumnBlock14_checked
  · exact depthFourColumnBlock15_checked
  · exact depthFourColumnBlock16_checked
  · exact depthFourColumnBlock17_checked
  · exact depthFourColumnBlock18_checked
  · exact depthFourColumnBlock19_checked
  · exact depthFourColumnBlock20_checked
  · exact depthFourColumnBlock21_checked
  · exact depthFourColumnBlock22_checked
  · exact depthFourColumnBlock23_checked
  · exact depthFourColumnBlock24_checked
  · exact depthFourColumnBlock25_checked
  · exact depthFourColumnBlock26_checked
  · exact depthFourColumnBlock27_checked
  · exact depthFourColumnBlock28_checked
  · exact depthFourColumnBlock29_checked
  · exact depthFourColumnBlock30_checked
  · exact depthFourColumnBlock31_checked
  · exact depthFourColumnBlock32_checked
  · exact depthFourColumnBlock33_checked
  · exact depthFourColumnBlock34_checked
  · exact depthFourColumnBlock35_checked
  · exact depthFourColumnBlock36_checked
  · exact depthFourColumnBlock37_checked
  · exact depthFourColumnBlock38_checked
  · exact depthFourColumnBlock39_checked
  · exact depthFourColumnBlock40_checked
  · exact depthFourColumnBlock41_checked
  · exact depthFourColumnBlock42_checked
  · exact depthFourColumnBlock43_checked
  · exact depthFourColumnBlock44_checked
  · exact depthFourColumnBlock45_checked
  · exact depthFourColumnBlock46_checked
  · exact depthFourColumnBlock47_checked
  · exact depthFourColumnBlock48_checked
  · exact depthFourColumnBlock49_checked
  · exact depthFourColumnBlock50_checked
  · exact depthFourColumnBlock51_checked
  · exact depthFourColumnBlock52_checked
  · exact depthFourColumnBlock53_checked
  · exact depthFourColumnBlock54_checked
  · exact depthFourColumnBlock55_checked
  · exact depthFourColumnBlock56_checked
  · exact depthFourColumnBlock57_checked
  · exact depthFourColumnBlock58_checked
  · exact depthFourColumnBlock59_checked
  · exact depthFourColumnBlock60_checked
  · exact depthFourColumnBlock61_checked
  · exact depthFourColumnBlock62_checked
  · exact depthFourColumnBlock63_checked
  · exact depthFourColumnBlock64_checked
  · exact depthFourColumnBlock65_checked
  · exact depthFourColumnBlock66_checked
  · exact depthFourColumnBlock67_checked
  · exact depthFourColumnBlock68_checked
  · exact depthFourColumnBlock69_checked
  · exact depthFourColumnBlock70_checked
  · exact depthFourColumnBlock71_checked
  · exact depthFourColumnBlock72_checked
  · exact depthFourColumnBlock73_checked
  · exact depthFourColumnBlock74_checked
  · exact depthFourColumnBlock75_checked
  · exact depthFourColumnBlock76_checked
  · exact depthFourColumnBlock77_checked
  · exact depthFourColumnBlock78_checked
  · exact depthFourColumnBlock79_checked
  · exact depthFourColumnBlock80_checked
  · exact depthFourColumnBlock81_checked
  · exact depthFourColumnBlock82_checked
  · exact depthFourColumnBlock83_checked

theorem depthFourCoset_solved_using_shared_columns {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourBase)) : SolvedBy 20 g :=
  depthFourCoset_solved_of_column_blocks phase17ColumnLayer16_sound
    (fun b => depthFourColumnBlocks[b.val]) depthFourColumnBlocks_checked reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
