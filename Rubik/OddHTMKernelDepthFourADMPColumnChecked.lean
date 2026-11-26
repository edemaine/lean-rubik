module

public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart0
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart1
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart2
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart3
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart4
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart5
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart6
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart7
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart8
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart9
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart10
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart11
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart12
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart13
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart14
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart15
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart16
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart17
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart18
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart19
public import Rubik.OddHTMKernelDepthFourADMPColumnCheckedPart20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

attribute [local irreducible] phase17ColumnLayer16

def depthFourADMPColumnBlocks : Vector DepthFourADMPColumnBlock 84 := #v[
  depthFourADMPColumnBlock0, depthFourADMPColumnBlock1, depthFourADMPColumnBlock2, depthFourADMPColumnBlock3, depthFourADMPColumnBlock4, depthFourADMPColumnBlock5,
  depthFourADMPColumnBlock6, depthFourADMPColumnBlock7, depthFourADMPColumnBlock8, depthFourADMPColumnBlock9, depthFourADMPColumnBlock10, depthFourADMPColumnBlock11,
  depthFourADMPColumnBlock12, depthFourADMPColumnBlock13, depthFourADMPColumnBlock14, depthFourADMPColumnBlock15, depthFourADMPColumnBlock16, depthFourADMPColumnBlock17,
  depthFourADMPColumnBlock18, depthFourADMPColumnBlock19, depthFourADMPColumnBlock20, depthFourADMPColumnBlock21, depthFourADMPColumnBlock22, depthFourADMPColumnBlock23,
  depthFourADMPColumnBlock24, depthFourADMPColumnBlock25, depthFourADMPColumnBlock26, depthFourADMPColumnBlock27, depthFourADMPColumnBlock28, depthFourADMPColumnBlock29,
  depthFourADMPColumnBlock30, depthFourADMPColumnBlock31, depthFourADMPColumnBlock32, depthFourADMPColumnBlock33, depthFourADMPColumnBlock34, depthFourADMPColumnBlock35,
  depthFourADMPColumnBlock36, depthFourADMPColumnBlock37, depthFourADMPColumnBlock38, depthFourADMPColumnBlock39, depthFourADMPColumnBlock40, depthFourADMPColumnBlock41,
  depthFourADMPColumnBlock42, depthFourADMPColumnBlock43, depthFourADMPColumnBlock44, depthFourADMPColumnBlock45, depthFourADMPColumnBlock46, depthFourADMPColumnBlock47,
  depthFourADMPColumnBlock48, depthFourADMPColumnBlock49, depthFourADMPColumnBlock50, depthFourADMPColumnBlock51, depthFourADMPColumnBlock52, depthFourADMPColumnBlock53,
  depthFourADMPColumnBlock54, depthFourADMPColumnBlock55, depthFourADMPColumnBlock56, depthFourADMPColumnBlock57, depthFourADMPColumnBlock58, depthFourADMPColumnBlock59,
  depthFourADMPColumnBlock60, depthFourADMPColumnBlock61, depthFourADMPColumnBlock62, depthFourADMPColumnBlock63, depthFourADMPColumnBlock64, depthFourADMPColumnBlock65,
  depthFourADMPColumnBlock66, depthFourADMPColumnBlock67, depthFourADMPColumnBlock68, depthFourADMPColumnBlock69, depthFourADMPColumnBlock70, depthFourADMPColumnBlock71,
  depthFourADMPColumnBlock72, depthFourADMPColumnBlock73, depthFourADMPColumnBlock74, depthFourADMPColumnBlock75, depthFourADMPColumnBlock76, depthFourADMPColumnBlock77,
  depthFourADMPColumnBlock78, depthFourADMPColumnBlock79, depthFourADMPColumnBlock80, depthFourADMPColumnBlock81, depthFourADMPColumnBlock82, depthFourADMPColumnBlock83
]

private theorem depthFourADMPColumnBlocks_checked (b : Fin 84) :
    checkDepthFourADMPColumnBlock phase17ColumnLayer16 b depthFourADMPColumnBlocks[b.val] = true := by
  fin_cases b
  · exact depthFourADMPColumnBlock0_checked
  · exact depthFourADMPColumnBlock1_checked
  · exact depthFourADMPColumnBlock2_checked
  · exact depthFourADMPColumnBlock3_checked
  · exact depthFourADMPColumnBlock4_checked
  · exact depthFourADMPColumnBlock5_checked
  · exact depthFourADMPColumnBlock6_checked
  · exact depthFourADMPColumnBlock7_checked
  · exact depthFourADMPColumnBlock8_checked
  · exact depthFourADMPColumnBlock9_checked
  · exact depthFourADMPColumnBlock10_checked
  · exact depthFourADMPColumnBlock11_checked
  · exact depthFourADMPColumnBlock12_checked
  · exact depthFourADMPColumnBlock13_checked
  · exact depthFourADMPColumnBlock14_checked
  · exact depthFourADMPColumnBlock15_checked
  · exact depthFourADMPColumnBlock16_checked
  · exact depthFourADMPColumnBlock17_checked
  · exact depthFourADMPColumnBlock18_checked
  · exact depthFourADMPColumnBlock19_checked
  · exact depthFourADMPColumnBlock20_checked
  · exact depthFourADMPColumnBlock21_checked
  · exact depthFourADMPColumnBlock22_checked
  · exact depthFourADMPColumnBlock23_checked
  · exact depthFourADMPColumnBlock24_checked
  · exact depthFourADMPColumnBlock25_checked
  · exact depthFourADMPColumnBlock26_checked
  · exact depthFourADMPColumnBlock27_checked
  · exact depthFourADMPColumnBlock28_checked
  · exact depthFourADMPColumnBlock29_checked
  · exact depthFourADMPColumnBlock30_checked
  · exact depthFourADMPColumnBlock31_checked
  · exact depthFourADMPColumnBlock32_checked
  · exact depthFourADMPColumnBlock33_checked
  · exact depthFourADMPColumnBlock34_checked
  · exact depthFourADMPColumnBlock35_checked
  · exact depthFourADMPColumnBlock36_checked
  · exact depthFourADMPColumnBlock37_checked
  · exact depthFourADMPColumnBlock38_checked
  · exact depthFourADMPColumnBlock39_checked
  · exact depthFourADMPColumnBlock40_checked
  · exact depthFourADMPColumnBlock41_checked
  · exact depthFourADMPColumnBlock42_checked
  · exact depthFourADMPColumnBlock43_checked
  · exact depthFourADMPColumnBlock44_checked
  · exact depthFourADMPColumnBlock45_checked
  · exact depthFourADMPColumnBlock46_checked
  · exact depthFourADMPColumnBlock47_checked
  · exact depthFourADMPColumnBlock48_checked
  · exact depthFourADMPColumnBlock49_checked
  · exact depthFourADMPColumnBlock50_checked
  · exact depthFourADMPColumnBlock51_checked
  · exact depthFourADMPColumnBlock52_checked
  · exact depthFourADMPColumnBlock53_checked
  · exact depthFourADMPColumnBlock54_checked
  · exact depthFourADMPColumnBlock55_checked
  · exact depthFourADMPColumnBlock56_checked
  · exact depthFourADMPColumnBlock57_checked
  · exact depthFourADMPColumnBlock58_checked
  · exact depthFourADMPColumnBlock59_checked
  · exact depthFourADMPColumnBlock60_checked
  · exact depthFourADMPColumnBlock61_checked
  · exact depthFourADMPColumnBlock62_checked
  · exact depthFourADMPColumnBlock63_checked
  · exact depthFourADMPColumnBlock64_checked
  · exact depthFourADMPColumnBlock65_checked
  · exact depthFourADMPColumnBlock66_checked
  · exact depthFourADMPColumnBlock67_checked
  · exact depthFourADMPColumnBlock68_checked
  · exact depthFourADMPColumnBlock69_checked
  · exact depthFourADMPColumnBlock70_checked
  · exact depthFourADMPColumnBlock71_checked
  · exact depthFourADMPColumnBlock72_checked
  · exact depthFourADMPColumnBlock73_checked
  · exact depthFourADMPColumnBlock74_checked
  · exact depthFourADMPColumnBlock75_checked
  · exact depthFourADMPColumnBlock76_checked
  · exact depthFourADMPColumnBlock77_checked
  · exact depthFourADMPColumnBlock78_checked
  · exact depthFourADMPColumnBlock79_checked
  · exact depthFourADMPColumnBlock80_checked
  · exact depthFourADMPColumnBlock81_checked
  · exact depthFourADMPColumnBlock82_checked
  · exact depthFourADMPColumnBlock83_checked

theorem depthFourADMP_solved_using_shared_columns {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourADMPBase)) : SolvedBy 20 g :=
  depthFourADMP_solved_of_column_blocks phase17ColumnLayer16_sound
    (fun b => depthFourADMPColumnBlocks[b.val]) depthFourADMPColumnBlocks_checked reachable phase

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
