module

public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart8
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart9
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart10
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart11
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart12
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart13
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart14
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart15
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart16
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart17
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart18
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart19
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart20
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShiftPart21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHQColumnShift (j : Fin 110) : RawColumnRoute :=
  (#v[depthFiveADMHQColumnShift0, depthFiveADMHQColumnShift1, depthFiveADMHQColumnShift2, depthFiveADMHQColumnShift3, depthFiveADMHQColumnShift4, depthFiveADMHQColumnShift5, depthFiveADMHQColumnShift6, depthFiveADMHQColumnShift7, depthFiveADMHQColumnShift8, depthFiveADMHQColumnShift9, depthFiveADMHQColumnShift10, depthFiveADMHQColumnShift11, depthFiveADMHQColumnShift12, depthFiveADMHQColumnShift13, depthFiveADMHQColumnShift14, depthFiveADMHQColumnShift15, depthFiveADMHQColumnShift16, depthFiveADMHQColumnShift17, depthFiveADMHQColumnShift18, depthFiveADMHQColumnShift19, depthFiveADMHQColumnShift20, depthFiveADMHQColumnShift21, depthFiveADMHQColumnShift22, depthFiveADMHQColumnShift23, depthFiveADMHQColumnShift24, depthFiveADMHQColumnShift25, depthFiveADMHQColumnShift26, depthFiveADMHQColumnShift27, depthFiveADMHQColumnShift28, depthFiveADMHQColumnShift29, depthFiveADMHQColumnShift30, depthFiveADMHQColumnShift31, depthFiveADMHQColumnShift32, depthFiveADMHQColumnShift33, depthFiveADMHQColumnShift34, depthFiveADMHQColumnShift35, depthFiveADMHQColumnShift36, depthFiveADMHQColumnShift37, depthFiveADMHQColumnShift38, depthFiveADMHQColumnShift39, depthFiveADMHQColumnShift40, depthFiveADMHQColumnShift41, depthFiveADMHQColumnShift42, depthFiveADMHQColumnShift43, depthFiveADMHQColumnShift44, depthFiveADMHQColumnShift45, depthFiveADMHQColumnShift46, depthFiveADMHQColumnShift47, depthFiveADMHQColumnShift48, depthFiveADMHQColumnShift49, depthFiveADMHQColumnShift50, depthFiveADMHQColumnShift51, depthFiveADMHQColumnShift52, depthFiveADMHQColumnShift53, depthFiveADMHQColumnShift54, depthFiveADMHQColumnShift55, depthFiveADMHQColumnShift56, depthFiveADMHQColumnShift57, depthFiveADMHQColumnShift58, depthFiveADMHQColumnShift59, depthFiveADMHQColumnShift60, depthFiveADMHQColumnShift61, depthFiveADMHQColumnShift62, depthFiveADMHQColumnShift63, depthFiveADMHQColumnShift64, depthFiveADMHQColumnShift65, depthFiveADMHQColumnShift66, depthFiveADMHQColumnShift67, depthFiveADMHQColumnShift68, depthFiveADMHQColumnShift69, depthFiveADMHQColumnShift70, depthFiveADMHQColumnShift71, depthFiveADMHQColumnShift72, depthFiveADMHQColumnShift73, depthFiveADMHQColumnShift74, depthFiveADMHQColumnShift75, depthFiveADMHQColumnShift76, depthFiveADMHQColumnShift77, depthFiveADMHQColumnShift78, depthFiveADMHQColumnShift79, depthFiveADMHQColumnShift80, depthFiveADMHQColumnShift81, depthFiveADMHQColumnShift82, depthFiveADMHQColumnShift83, depthFiveADMHQColumnShift84, depthFiveADMHQColumnShift85, depthFiveADMHQColumnShift86, depthFiveADMHQColumnShift87, depthFiveADMHQColumnShift88, depthFiveADMHQColumnShift89, depthFiveADMHQColumnShift90, depthFiveADMHQColumnShift91, depthFiveADMHQColumnShift92, depthFiveADMHQColumnShift93, depthFiveADMHQColumnShift94, depthFiveADMHQColumnShift95, depthFiveADMHQColumnShift96, depthFiveADMHQColumnShift97, depthFiveADMHQColumnShift98, depthFiveADMHQColumnShift99, depthFiveADMHQColumnShift100, depthFiveADMHQColumnShift101, depthFiveADMHQColumnShift102, depthFiveADMHQColumnShift103, depthFiveADMHQColumnShift104, depthFiveADMHQColumnShift105, depthFiveADMHQColumnShift106, depthFiveADMHQColumnShift107, depthFiveADMHQColumnShift108, depthFiveADMHQColumnShift109])[j.val]

theorem depthFiveADMHQColumnShift_valid (j : Fin 110) :
    (depthFiveADMHQColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveADMHQEntry j).shift)) := by
  fin_cases j
  · exact depthFiveADMHQColumnShift0_valid
  · exact depthFiveADMHQColumnShift1_valid
  · exact depthFiveADMHQColumnShift2_valid
  · exact depthFiveADMHQColumnShift3_valid
  · exact depthFiveADMHQColumnShift4_valid
  · exact depthFiveADMHQColumnShift5_valid
  · exact depthFiveADMHQColumnShift6_valid
  · exact depthFiveADMHQColumnShift7_valid
  · exact depthFiveADMHQColumnShift8_valid
  · exact depthFiveADMHQColumnShift9_valid
  · exact depthFiveADMHQColumnShift10_valid
  · exact depthFiveADMHQColumnShift11_valid
  · exact depthFiveADMHQColumnShift12_valid
  · exact depthFiveADMHQColumnShift13_valid
  · exact depthFiveADMHQColumnShift14_valid
  · exact depthFiveADMHQColumnShift15_valid
  · exact depthFiveADMHQColumnShift16_valid
  · exact depthFiveADMHQColumnShift17_valid
  · exact depthFiveADMHQColumnShift18_valid
  · exact depthFiveADMHQColumnShift19_valid
  · exact depthFiveADMHQColumnShift20_valid
  · exact depthFiveADMHQColumnShift21_valid
  · exact depthFiveADMHQColumnShift22_valid
  · exact depthFiveADMHQColumnShift23_valid
  · exact depthFiveADMHQColumnShift24_valid
  · exact depthFiveADMHQColumnShift25_valid
  · exact depthFiveADMHQColumnShift26_valid
  · exact depthFiveADMHQColumnShift27_valid
  · exact depthFiveADMHQColumnShift28_valid
  · exact depthFiveADMHQColumnShift29_valid
  · exact depthFiveADMHQColumnShift30_valid
  · exact depthFiveADMHQColumnShift31_valid
  · exact depthFiveADMHQColumnShift32_valid
  · exact depthFiveADMHQColumnShift33_valid
  · exact depthFiveADMHQColumnShift34_valid
  · exact depthFiveADMHQColumnShift35_valid
  · exact depthFiveADMHQColumnShift36_valid
  · exact depthFiveADMHQColumnShift37_valid
  · exact depthFiveADMHQColumnShift38_valid
  · exact depthFiveADMHQColumnShift39_valid
  · exact depthFiveADMHQColumnShift40_valid
  · exact depthFiveADMHQColumnShift41_valid
  · exact depthFiveADMHQColumnShift42_valid
  · exact depthFiveADMHQColumnShift43_valid
  · exact depthFiveADMHQColumnShift44_valid
  · exact depthFiveADMHQColumnShift45_valid
  · exact depthFiveADMHQColumnShift46_valid
  · exact depthFiveADMHQColumnShift47_valid
  · exact depthFiveADMHQColumnShift48_valid
  · exact depthFiveADMHQColumnShift49_valid
  · exact depthFiveADMHQColumnShift50_valid
  · exact depthFiveADMHQColumnShift51_valid
  · exact depthFiveADMHQColumnShift52_valid
  · exact depthFiveADMHQColumnShift53_valid
  · exact depthFiveADMHQColumnShift54_valid
  · exact depthFiveADMHQColumnShift55_valid
  · exact depthFiveADMHQColumnShift56_valid
  · exact depthFiveADMHQColumnShift57_valid
  · exact depthFiveADMHQColumnShift58_valid
  · exact depthFiveADMHQColumnShift59_valid
  · exact depthFiveADMHQColumnShift60_valid
  · exact depthFiveADMHQColumnShift61_valid
  · exact depthFiveADMHQColumnShift62_valid
  · exact depthFiveADMHQColumnShift63_valid
  · exact depthFiveADMHQColumnShift64_valid
  · exact depthFiveADMHQColumnShift65_valid
  · exact depthFiveADMHQColumnShift66_valid
  · exact depthFiveADMHQColumnShift67_valid
  · exact depthFiveADMHQColumnShift68_valid
  · exact depthFiveADMHQColumnShift69_valid
  · exact depthFiveADMHQColumnShift70_valid
  · exact depthFiveADMHQColumnShift71_valid
  · exact depthFiveADMHQColumnShift72_valid
  · exact depthFiveADMHQColumnShift73_valid
  · exact depthFiveADMHQColumnShift74_valid
  · exact depthFiveADMHQColumnShift75_valid
  · exact depthFiveADMHQColumnShift76_valid
  · exact depthFiveADMHQColumnShift77_valid
  · exact depthFiveADMHQColumnShift78_valid
  · exact depthFiveADMHQColumnShift79_valid
  · exact depthFiveADMHQColumnShift80_valid
  · exact depthFiveADMHQColumnShift81_valid
  · exact depthFiveADMHQColumnShift82_valid
  · exact depthFiveADMHQColumnShift83_valid
  · exact depthFiveADMHQColumnShift84_valid
  · exact depthFiveADMHQColumnShift85_valid
  · exact depthFiveADMHQColumnShift86_valid
  · exact depthFiveADMHQColumnShift87_valid
  · exact depthFiveADMHQColumnShift88_valid
  · exact depthFiveADMHQColumnShift89_valid
  · exact depthFiveADMHQColumnShift90_valid
  · exact depthFiveADMHQColumnShift91_valid
  · exact depthFiveADMHQColumnShift92_valid
  · exact depthFiveADMHQColumnShift93_valid
  · exact depthFiveADMHQColumnShift94_valid
  · exact depthFiveADMHQColumnShift95_valid
  · exact depthFiveADMHQColumnShift96_valid
  · exact depthFiveADMHQColumnShift97_valid
  · exact depthFiveADMHQColumnShift98_valid
  · exact depthFiveADMHQColumnShift99_valid
  · exact depthFiveADMHQColumnShift100_valid
  · exact depthFiveADMHQColumnShift101_valid
  · exact depthFiveADMHQColumnShift102_valid
  · exact depthFiveADMHQColumnShift103_valid
  · exact depthFiveADMHQColumnShift104_valid
  · exact depthFiveADMHQColumnShift105_valid
  · exact depthFiveADMHQColumnShift106_valid
  · exact depthFiveADMHQColumnShift107_valid
  · exact depthFiveADMHQColumnShift108_valid
  · exact depthFiveADMHQColumnShift109_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
