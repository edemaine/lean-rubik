module

public import Rubik.OddHTMKernelDepthSixADMPADColumnCover
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart0
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart1
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart2
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart3
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart4
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart5
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart6
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart7
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart8
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart9
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart10
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart11
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart12
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart13
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart14
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart15
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart16
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart17
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart18
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart19
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart20
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart21
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart22
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart23
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart24
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart25
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart26
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart27
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart28
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart29
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart30
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart31
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart32
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart33
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart34
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart35
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart36
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart37
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart38
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart39
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart40
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart41
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart42
public import Rubik.OddHTMKernelDepthSixADMPADColumnCheckedPart43
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

attribute [local irreducible] checkADMPADColumnBlock

def depthSixADMPADColumnBlocks : Vector ADMPADColumnBlock 173 := #v[
  depthSixADMPADColumnBlock0, depthSixADMPADColumnBlock1, depthSixADMPADColumnBlock2, depthSixADMPADColumnBlock3,
  depthSixADMPADColumnBlock4, depthSixADMPADColumnBlock5, depthSixADMPADColumnBlock6, depthSixADMPADColumnBlock7,
  depthSixADMPADColumnBlock8, depthSixADMPADColumnBlock9, depthSixADMPADColumnBlock10, depthSixADMPADColumnBlock11,
  depthSixADMPADColumnBlock12, depthSixADMPADColumnBlock13, depthSixADMPADColumnBlock14, depthSixADMPADColumnBlock15,
  depthSixADMPADColumnBlock16, depthSixADMPADColumnBlock17, depthSixADMPADColumnBlock18, depthSixADMPADColumnBlock19,
  depthSixADMPADColumnBlock20, depthSixADMPADColumnBlock21, depthSixADMPADColumnBlock22, depthSixADMPADColumnBlock23,
  depthSixADMPADColumnBlock24, depthSixADMPADColumnBlock25, depthSixADMPADColumnBlock26, depthSixADMPADColumnBlock27,
  depthSixADMPADColumnBlock28, depthSixADMPADColumnBlock29, depthSixADMPADColumnBlock30, depthSixADMPADColumnBlock31,
  depthSixADMPADColumnBlock32, depthSixADMPADColumnBlock33, depthSixADMPADColumnBlock34, depthSixADMPADColumnBlock35,
  depthSixADMPADColumnBlock36, depthSixADMPADColumnBlock37, depthSixADMPADColumnBlock38, depthSixADMPADColumnBlock39,
  depthSixADMPADColumnBlock40, depthSixADMPADColumnBlock41, depthSixADMPADColumnBlock42, depthSixADMPADColumnBlock43,
  depthSixADMPADColumnBlock44, depthSixADMPADColumnBlock45, depthSixADMPADColumnBlock46, depthSixADMPADColumnBlock47,
  depthSixADMPADColumnBlock48, depthSixADMPADColumnBlock49, depthSixADMPADColumnBlock50, depthSixADMPADColumnBlock51,
  depthSixADMPADColumnBlock52, depthSixADMPADColumnBlock53, depthSixADMPADColumnBlock54, depthSixADMPADColumnBlock55,
  depthSixADMPADColumnBlock56, depthSixADMPADColumnBlock57, depthSixADMPADColumnBlock58, depthSixADMPADColumnBlock59,
  depthSixADMPADColumnBlock60, depthSixADMPADColumnBlock61, depthSixADMPADColumnBlock62, depthSixADMPADColumnBlock63,
  depthSixADMPADColumnBlock64, depthSixADMPADColumnBlock65, depthSixADMPADColumnBlock66, depthSixADMPADColumnBlock67,
  depthSixADMPADColumnBlock68, depthSixADMPADColumnBlock69, depthSixADMPADColumnBlock70, depthSixADMPADColumnBlock71,
  depthSixADMPADColumnBlock72, depthSixADMPADColumnBlock73, depthSixADMPADColumnBlock74, depthSixADMPADColumnBlock75,
  depthSixADMPADColumnBlock76, depthSixADMPADColumnBlock77, depthSixADMPADColumnBlock78, depthSixADMPADColumnBlock79,
  depthSixADMPADColumnBlock80, depthSixADMPADColumnBlock81, depthSixADMPADColumnBlock82, depthSixADMPADColumnBlock83,
  depthSixADMPADColumnBlock84, depthSixADMPADColumnBlock85, depthSixADMPADColumnBlock86, depthSixADMPADColumnBlock87,
  depthSixADMPADColumnBlock88, depthSixADMPADColumnBlock89, depthSixADMPADColumnBlock90, depthSixADMPADColumnBlock91,
  depthSixADMPADColumnBlock92, depthSixADMPADColumnBlock93, depthSixADMPADColumnBlock94, depthSixADMPADColumnBlock95,
  depthSixADMPADColumnBlock96, depthSixADMPADColumnBlock97, depthSixADMPADColumnBlock98, depthSixADMPADColumnBlock99,
  depthSixADMPADColumnBlock100, depthSixADMPADColumnBlock101, depthSixADMPADColumnBlock102, depthSixADMPADColumnBlock103,
  depthSixADMPADColumnBlock104, depthSixADMPADColumnBlock105, depthSixADMPADColumnBlock106, depthSixADMPADColumnBlock107,
  depthSixADMPADColumnBlock108, depthSixADMPADColumnBlock109, depthSixADMPADColumnBlock110, depthSixADMPADColumnBlock111,
  depthSixADMPADColumnBlock112, depthSixADMPADColumnBlock113, depthSixADMPADColumnBlock114, depthSixADMPADColumnBlock115,
  depthSixADMPADColumnBlock116, depthSixADMPADColumnBlock117, depthSixADMPADColumnBlock118, depthSixADMPADColumnBlock119,
  depthSixADMPADColumnBlock120, depthSixADMPADColumnBlock121, depthSixADMPADColumnBlock122, depthSixADMPADColumnBlock123,
  depthSixADMPADColumnBlock124, depthSixADMPADColumnBlock125, depthSixADMPADColumnBlock126, depthSixADMPADColumnBlock127,
  depthSixADMPADColumnBlock128, depthSixADMPADColumnBlock129, depthSixADMPADColumnBlock130, depthSixADMPADColumnBlock131,
  depthSixADMPADColumnBlock132, depthSixADMPADColumnBlock133, depthSixADMPADColumnBlock134, depthSixADMPADColumnBlock135,
  depthSixADMPADColumnBlock136, depthSixADMPADColumnBlock137, depthSixADMPADColumnBlock138, depthSixADMPADColumnBlock139,
  depthSixADMPADColumnBlock140, depthSixADMPADColumnBlock141, depthSixADMPADColumnBlock142, depthSixADMPADColumnBlock143,
  depthSixADMPADColumnBlock144, depthSixADMPADColumnBlock145, depthSixADMPADColumnBlock146, depthSixADMPADColumnBlock147,
  depthSixADMPADColumnBlock148, depthSixADMPADColumnBlock149, depthSixADMPADColumnBlock150, depthSixADMPADColumnBlock151,
  depthSixADMPADColumnBlock152, depthSixADMPADColumnBlock153, depthSixADMPADColumnBlock154, depthSixADMPADColumnBlock155,
  depthSixADMPADColumnBlock156, depthSixADMPADColumnBlock157, depthSixADMPADColumnBlock158, depthSixADMPADColumnBlock159,
  depthSixADMPADColumnBlock160, depthSixADMPADColumnBlock161, depthSixADMPADColumnBlock162, depthSixADMPADColumnBlock163,
  depthSixADMPADColumnBlock164, depthSixADMPADColumnBlock165, depthSixADMPADColumnBlock166, depthSixADMPADColumnBlock167,
  depthSixADMPADColumnBlock168, depthSixADMPADColumnBlock169, depthSixADMPADColumnBlock170, depthSixADMPADColumnBlock171,
  depthSixADMPADColumnBlock172
]

private theorem depthSixADMPADColumnBlocks_checked (b : Fin 173) :
    checkADMPADColumnBlock b depthSixADMPADColumnBlocks[b.val] = true := by
  fin_cases b
  · exact depthSixADMPADColumnBlock0_checked
  · exact depthSixADMPADColumnBlock1_checked
  · exact depthSixADMPADColumnBlock2_checked
  · exact depthSixADMPADColumnBlock3_checked
  · exact depthSixADMPADColumnBlock4_checked
  · exact depthSixADMPADColumnBlock5_checked
  · exact depthSixADMPADColumnBlock6_checked
  · exact depthSixADMPADColumnBlock7_checked
  · exact depthSixADMPADColumnBlock8_checked
  · exact depthSixADMPADColumnBlock9_checked
  · exact depthSixADMPADColumnBlock10_checked
  · exact depthSixADMPADColumnBlock11_checked
  · exact depthSixADMPADColumnBlock12_checked
  · exact depthSixADMPADColumnBlock13_checked
  · exact depthSixADMPADColumnBlock14_checked
  · exact depthSixADMPADColumnBlock15_checked
  · exact depthSixADMPADColumnBlock16_checked
  · exact depthSixADMPADColumnBlock17_checked
  · exact depthSixADMPADColumnBlock18_checked
  · exact depthSixADMPADColumnBlock19_checked
  · exact depthSixADMPADColumnBlock20_checked
  · exact depthSixADMPADColumnBlock21_checked
  · exact depthSixADMPADColumnBlock22_checked
  · exact depthSixADMPADColumnBlock23_checked
  · exact depthSixADMPADColumnBlock24_checked
  · exact depthSixADMPADColumnBlock25_checked
  · exact depthSixADMPADColumnBlock26_checked
  · exact depthSixADMPADColumnBlock27_checked
  · exact depthSixADMPADColumnBlock28_checked
  · exact depthSixADMPADColumnBlock29_checked
  · exact depthSixADMPADColumnBlock30_checked
  · exact depthSixADMPADColumnBlock31_checked
  · exact depthSixADMPADColumnBlock32_checked
  · exact depthSixADMPADColumnBlock33_checked
  · exact depthSixADMPADColumnBlock34_checked
  · exact depthSixADMPADColumnBlock35_checked
  · exact depthSixADMPADColumnBlock36_checked
  · exact depthSixADMPADColumnBlock37_checked
  · exact depthSixADMPADColumnBlock38_checked
  · exact depthSixADMPADColumnBlock39_checked
  · exact depthSixADMPADColumnBlock40_checked
  · exact depthSixADMPADColumnBlock41_checked
  · exact depthSixADMPADColumnBlock42_checked
  · exact depthSixADMPADColumnBlock43_checked
  · exact depthSixADMPADColumnBlock44_checked
  · exact depthSixADMPADColumnBlock45_checked
  · exact depthSixADMPADColumnBlock46_checked
  · exact depthSixADMPADColumnBlock47_checked
  · exact depthSixADMPADColumnBlock48_checked
  · exact depthSixADMPADColumnBlock49_checked
  · exact depthSixADMPADColumnBlock50_checked
  · exact depthSixADMPADColumnBlock51_checked
  · exact depthSixADMPADColumnBlock52_checked
  · exact depthSixADMPADColumnBlock53_checked
  · exact depthSixADMPADColumnBlock54_checked
  · exact depthSixADMPADColumnBlock55_checked
  · exact depthSixADMPADColumnBlock56_checked
  · exact depthSixADMPADColumnBlock57_checked
  · exact depthSixADMPADColumnBlock58_checked
  · exact depthSixADMPADColumnBlock59_checked
  · exact depthSixADMPADColumnBlock60_checked
  · exact depthSixADMPADColumnBlock61_checked
  · exact depthSixADMPADColumnBlock62_checked
  · exact depthSixADMPADColumnBlock63_checked
  · exact depthSixADMPADColumnBlock64_checked
  · exact depthSixADMPADColumnBlock65_checked
  · exact depthSixADMPADColumnBlock66_checked
  · exact depthSixADMPADColumnBlock67_checked
  · exact depthSixADMPADColumnBlock68_checked
  · exact depthSixADMPADColumnBlock69_checked
  · exact depthSixADMPADColumnBlock70_checked
  · exact depthSixADMPADColumnBlock71_checked
  · exact depthSixADMPADColumnBlock72_checked
  · exact depthSixADMPADColumnBlock73_checked
  · exact depthSixADMPADColumnBlock74_checked
  · exact depthSixADMPADColumnBlock75_checked
  · exact depthSixADMPADColumnBlock76_checked
  · exact depthSixADMPADColumnBlock77_checked
  · exact depthSixADMPADColumnBlock78_checked
  · exact depthSixADMPADColumnBlock79_checked
  · exact depthSixADMPADColumnBlock80_checked
  · exact depthSixADMPADColumnBlock81_checked
  · exact depthSixADMPADColumnBlock82_checked
  · exact depthSixADMPADColumnBlock83_checked
  · exact depthSixADMPADColumnBlock84_checked
  · exact depthSixADMPADColumnBlock85_checked
  · exact depthSixADMPADColumnBlock86_checked
  · exact depthSixADMPADColumnBlock87_checked
  · exact depthSixADMPADColumnBlock88_checked
  · exact depthSixADMPADColumnBlock89_checked
  · exact depthSixADMPADColumnBlock90_checked
  · exact depthSixADMPADColumnBlock91_checked
  · exact depthSixADMPADColumnBlock92_checked
  · exact depthSixADMPADColumnBlock93_checked
  · exact depthSixADMPADColumnBlock94_checked
  · exact depthSixADMPADColumnBlock95_checked
  · exact depthSixADMPADColumnBlock96_checked
  · exact depthSixADMPADColumnBlock97_checked
  · exact depthSixADMPADColumnBlock98_checked
  · exact depthSixADMPADColumnBlock99_checked
  · exact depthSixADMPADColumnBlock100_checked
  · exact depthSixADMPADColumnBlock101_checked
  · exact depthSixADMPADColumnBlock102_checked
  · exact depthSixADMPADColumnBlock103_checked
  · exact depthSixADMPADColumnBlock104_checked
  · exact depthSixADMPADColumnBlock105_checked
  · exact depthSixADMPADColumnBlock106_checked
  · exact depthSixADMPADColumnBlock107_checked
  · exact depthSixADMPADColumnBlock108_checked
  · exact depthSixADMPADColumnBlock109_checked
  · exact depthSixADMPADColumnBlock110_checked
  · exact depthSixADMPADColumnBlock111_checked
  · exact depthSixADMPADColumnBlock112_checked
  · exact depthSixADMPADColumnBlock113_checked
  · exact depthSixADMPADColumnBlock114_checked
  · exact depthSixADMPADColumnBlock115_checked
  · exact depthSixADMPADColumnBlock116_checked
  · exact depthSixADMPADColumnBlock117_checked
  · exact depthSixADMPADColumnBlock118_checked
  · exact depthSixADMPADColumnBlock119_checked
  · exact depthSixADMPADColumnBlock120_checked
  · exact depthSixADMPADColumnBlock121_checked
  · exact depthSixADMPADColumnBlock122_checked
  · exact depthSixADMPADColumnBlock123_checked
  · exact depthSixADMPADColumnBlock124_checked
  · exact depthSixADMPADColumnBlock125_checked
  · exact depthSixADMPADColumnBlock126_checked
  · exact depthSixADMPADColumnBlock127_checked
  · exact depthSixADMPADColumnBlock128_checked
  · exact depthSixADMPADColumnBlock129_checked
  · exact depthSixADMPADColumnBlock130_checked
  · exact depthSixADMPADColumnBlock131_checked
  · exact depthSixADMPADColumnBlock132_checked
  · exact depthSixADMPADColumnBlock133_checked
  · exact depthSixADMPADColumnBlock134_checked
  · exact depthSixADMPADColumnBlock135_checked
  · exact depthSixADMPADColumnBlock136_checked
  · exact depthSixADMPADColumnBlock137_checked
  · exact depthSixADMPADColumnBlock138_checked
  · exact depthSixADMPADColumnBlock139_checked
  · exact depthSixADMPADColumnBlock140_checked
  · exact depthSixADMPADColumnBlock141_checked
  · exact depthSixADMPADColumnBlock142_checked
  · exact depthSixADMPADColumnBlock143_checked
  · exact depthSixADMPADColumnBlock144_checked
  · exact depthSixADMPADColumnBlock145_checked
  · exact depthSixADMPADColumnBlock146_checked
  · exact depthSixADMPADColumnBlock147_checked
  · exact depthSixADMPADColumnBlock148_checked
  · exact depthSixADMPADColumnBlock149_checked
  · exact depthSixADMPADColumnBlock150_checked
  · exact depthSixADMPADColumnBlock151_checked
  · exact depthSixADMPADColumnBlock152_checked
  · exact depthSixADMPADColumnBlock153_checked
  · exact depthSixADMPADColumnBlock154_checked
  · exact depthSixADMPADColumnBlock155_checked
  · exact depthSixADMPADColumnBlock156_checked
  · exact depthSixADMPADColumnBlock157_checked
  · exact depthSixADMPADColumnBlock158_checked
  · exact depthSixADMPADColumnBlock159_checked
  · exact depthSixADMPADColumnBlock160_checked
  · exact depthSixADMPADColumnBlock161_checked
  · exact depthSixADMPADColumnBlock162_checked
  · exact depthSixADMPADColumnBlock163_checked
  · exact depthSixADMPADColumnBlock164_checked
  · exact depthSixADMPADColumnBlock165_checked
  · exact depthSixADMPADColumnBlock166_checked
  · exact depthSixADMPADColumnBlock167_checked
  · exact depthSixADMPADColumnBlock168_checked
  · exact depthSixADMPADColumnBlock169_checked
  · exact depthSixADMPADColumnBlock170_checked
  · exact depthSixADMPADColumnBlock171_checked
  · exact depthSixADMPADColumnBlock172_checked

theorem depthSixADMPAD_solved {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne depthSixADMPADPosition) : SolvedBy 20 g :=
  depthSixADMPAD_solved_of_column_blocks (fun b => depthSixADMPADColumnBlocks[b.val])
    depthSixADMPADColumnBlocks_checked reachable phase

theorem depthSixADMPADKey_twenty (w : List Turn) (key : validWordKey w = depthSixADMPADKey) :
    SolvedBy 20 (eval action w) := by
  have sameJob : jobKey w = jobKey (depthSixADMPADBase.map turnAt) := by
    simpa only [depthSixADMPADKey, validWordKey_unpack] using congrArg ValidJobKey.unpack key
  exact depthSixADMPAD_solved (word_mem_cubeGroup w) (phaseOne_of_jobKey_eq sameJob)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
