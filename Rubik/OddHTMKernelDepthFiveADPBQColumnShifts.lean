module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart8
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart9
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart10
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart11
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart12
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart13
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart14
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart15
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart16
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart17
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart18
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart19
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart20
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart21
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart22
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart23
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShiftPart24
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnShift (j : Fin 121) : RawColumnRoute :=
  (#v[depthFiveADPBQColumnShift0, depthFiveADPBQColumnShift1, depthFiveADPBQColumnShift2, depthFiveADPBQColumnShift3, depthFiveADPBQColumnShift4, depthFiveADPBQColumnShift5, depthFiveADPBQColumnShift6, depthFiveADPBQColumnShift7, depthFiveADPBQColumnShift8, depthFiveADPBQColumnShift9, depthFiveADPBQColumnShift10, depthFiveADPBQColumnShift11, depthFiveADPBQColumnShift12, depthFiveADPBQColumnShift13, depthFiveADPBQColumnShift14, depthFiveADPBQColumnShift15, depthFiveADPBQColumnShift16, depthFiveADPBQColumnShift17, depthFiveADPBQColumnShift18, depthFiveADPBQColumnShift19, depthFiveADPBQColumnShift20, depthFiveADPBQColumnShift21, depthFiveADPBQColumnShift22, depthFiveADPBQColumnShift23, depthFiveADPBQColumnShift24, depthFiveADPBQColumnShift25, depthFiveADPBQColumnShift26, depthFiveADPBQColumnShift27, depthFiveADPBQColumnShift28, depthFiveADPBQColumnShift29, depthFiveADPBQColumnShift30, depthFiveADPBQColumnShift31, depthFiveADPBQColumnShift32, depthFiveADPBQColumnShift33, depthFiveADPBQColumnShift34, depthFiveADPBQColumnShift35, depthFiveADPBQColumnShift36, depthFiveADPBQColumnShift37, depthFiveADPBQColumnShift38, depthFiveADPBQColumnShift39, depthFiveADPBQColumnShift40, depthFiveADPBQColumnShift41, depthFiveADPBQColumnShift42, depthFiveADPBQColumnShift43, depthFiveADPBQColumnShift44, depthFiveADPBQColumnShift45, depthFiveADPBQColumnShift46, depthFiveADPBQColumnShift47, depthFiveADPBQColumnShift48, depthFiveADPBQColumnShift49, depthFiveADPBQColumnShift50, depthFiveADPBQColumnShift51, depthFiveADPBQColumnShift52, depthFiveADPBQColumnShift53, depthFiveADPBQColumnShift54, depthFiveADPBQColumnShift55, depthFiveADPBQColumnShift56, depthFiveADPBQColumnShift57, depthFiveADPBQColumnShift58, depthFiveADPBQColumnShift59, depthFiveADPBQColumnShift60, depthFiveADPBQColumnShift61, depthFiveADPBQColumnShift62, depthFiveADPBQColumnShift63, depthFiveADPBQColumnShift64, depthFiveADPBQColumnShift65, depthFiveADPBQColumnShift66, depthFiveADPBQColumnShift67, depthFiveADPBQColumnShift68, depthFiveADPBQColumnShift69, depthFiveADPBQColumnShift70, depthFiveADPBQColumnShift71, depthFiveADPBQColumnShift72, depthFiveADPBQColumnShift73, depthFiveADPBQColumnShift74, depthFiveADPBQColumnShift75, depthFiveADPBQColumnShift76, depthFiveADPBQColumnShift77, depthFiveADPBQColumnShift78, depthFiveADPBQColumnShift79, depthFiveADPBQColumnShift80, depthFiveADPBQColumnShift81, depthFiveADPBQColumnShift82, depthFiveADPBQColumnShift83, depthFiveADPBQColumnShift84, depthFiveADPBQColumnShift85, depthFiveADPBQColumnShift86, depthFiveADPBQColumnShift87, depthFiveADPBQColumnShift88, depthFiveADPBQColumnShift89, depthFiveADPBQColumnShift90, depthFiveADPBQColumnShift91, depthFiveADPBQColumnShift92, depthFiveADPBQColumnShift93, depthFiveADPBQColumnShift94, depthFiveADPBQColumnShift95, depthFiveADPBQColumnShift96, depthFiveADPBQColumnShift97, depthFiveADPBQColumnShift98, depthFiveADPBQColumnShift99, depthFiveADPBQColumnShift100, depthFiveADPBQColumnShift101, depthFiveADPBQColumnShift102, depthFiveADPBQColumnShift103, depthFiveADPBQColumnShift104, depthFiveADPBQColumnShift105, depthFiveADPBQColumnShift106, depthFiveADPBQColumnShift107, depthFiveADPBQColumnShift108, depthFiveADPBQColumnShift109, depthFiveADPBQColumnShift110, depthFiveADPBQColumnShift111, depthFiveADPBQColumnShift112, depthFiveADPBQColumnShift113, depthFiveADPBQColumnShift114, depthFiveADPBQColumnShift115, depthFiveADPBQColumnShift116, depthFiveADPBQColumnShift117, depthFiveADPBQColumnShift118, depthFiveADPBQColumnShift119, depthFiveADPBQColumnShift120])[j.val]

theorem depthFiveADPBQColumnShift_valid (j : Fin 121) :
    (depthFiveADPBQColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveADPBQEntry j).shift)) := by
  fin_cases j
  · exact depthFiveADPBQColumnShift0_valid
  · exact depthFiveADPBQColumnShift1_valid
  · exact depthFiveADPBQColumnShift2_valid
  · exact depthFiveADPBQColumnShift3_valid
  · exact depthFiveADPBQColumnShift4_valid
  · exact depthFiveADPBQColumnShift5_valid
  · exact depthFiveADPBQColumnShift6_valid
  · exact depthFiveADPBQColumnShift7_valid
  · exact depthFiveADPBQColumnShift8_valid
  · exact depthFiveADPBQColumnShift9_valid
  · exact depthFiveADPBQColumnShift10_valid
  · exact depthFiveADPBQColumnShift11_valid
  · exact depthFiveADPBQColumnShift12_valid
  · exact depthFiveADPBQColumnShift13_valid
  · exact depthFiveADPBQColumnShift14_valid
  · exact depthFiveADPBQColumnShift15_valid
  · exact depthFiveADPBQColumnShift16_valid
  · exact depthFiveADPBQColumnShift17_valid
  · exact depthFiveADPBQColumnShift18_valid
  · exact depthFiveADPBQColumnShift19_valid
  · exact depthFiveADPBQColumnShift20_valid
  · exact depthFiveADPBQColumnShift21_valid
  · exact depthFiveADPBQColumnShift22_valid
  · exact depthFiveADPBQColumnShift23_valid
  · exact depthFiveADPBQColumnShift24_valid
  · exact depthFiveADPBQColumnShift25_valid
  · exact depthFiveADPBQColumnShift26_valid
  · exact depthFiveADPBQColumnShift27_valid
  · exact depthFiveADPBQColumnShift28_valid
  · exact depthFiveADPBQColumnShift29_valid
  · exact depthFiveADPBQColumnShift30_valid
  · exact depthFiveADPBQColumnShift31_valid
  · exact depthFiveADPBQColumnShift32_valid
  · exact depthFiveADPBQColumnShift33_valid
  · exact depthFiveADPBQColumnShift34_valid
  · exact depthFiveADPBQColumnShift35_valid
  · exact depthFiveADPBQColumnShift36_valid
  · exact depthFiveADPBQColumnShift37_valid
  · exact depthFiveADPBQColumnShift38_valid
  · exact depthFiveADPBQColumnShift39_valid
  · exact depthFiveADPBQColumnShift40_valid
  · exact depthFiveADPBQColumnShift41_valid
  · exact depthFiveADPBQColumnShift42_valid
  · exact depthFiveADPBQColumnShift43_valid
  · exact depthFiveADPBQColumnShift44_valid
  · exact depthFiveADPBQColumnShift45_valid
  · exact depthFiveADPBQColumnShift46_valid
  · exact depthFiveADPBQColumnShift47_valid
  · exact depthFiveADPBQColumnShift48_valid
  · exact depthFiveADPBQColumnShift49_valid
  · exact depthFiveADPBQColumnShift50_valid
  · exact depthFiveADPBQColumnShift51_valid
  · exact depthFiveADPBQColumnShift52_valid
  · exact depthFiveADPBQColumnShift53_valid
  · exact depthFiveADPBQColumnShift54_valid
  · exact depthFiveADPBQColumnShift55_valid
  · exact depthFiveADPBQColumnShift56_valid
  · exact depthFiveADPBQColumnShift57_valid
  · exact depthFiveADPBQColumnShift58_valid
  · exact depthFiveADPBQColumnShift59_valid
  · exact depthFiveADPBQColumnShift60_valid
  · exact depthFiveADPBQColumnShift61_valid
  · exact depthFiveADPBQColumnShift62_valid
  · exact depthFiveADPBQColumnShift63_valid
  · exact depthFiveADPBQColumnShift64_valid
  · exact depthFiveADPBQColumnShift65_valid
  · exact depthFiveADPBQColumnShift66_valid
  · exact depthFiveADPBQColumnShift67_valid
  · exact depthFiveADPBQColumnShift68_valid
  · exact depthFiveADPBQColumnShift69_valid
  · exact depthFiveADPBQColumnShift70_valid
  · exact depthFiveADPBQColumnShift71_valid
  · exact depthFiveADPBQColumnShift72_valid
  · exact depthFiveADPBQColumnShift73_valid
  · exact depthFiveADPBQColumnShift74_valid
  · exact depthFiveADPBQColumnShift75_valid
  · exact depthFiveADPBQColumnShift76_valid
  · exact depthFiveADPBQColumnShift77_valid
  · exact depthFiveADPBQColumnShift78_valid
  · exact depthFiveADPBQColumnShift79_valid
  · exact depthFiveADPBQColumnShift80_valid
  · exact depthFiveADPBQColumnShift81_valid
  · exact depthFiveADPBQColumnShift82_valid
  · exact depthFiveADPBQColumnShift83_valid
  · exact depthFiveADPBQColumnShift84_valid
  · exact depthFiveADPBQColumnShift85_valid
  · exact depthFiveADPBQColumnShift86_valid
  · exact depthFiveADPBQColumnShift87_valid
  · exact depthFiveADPBQColumnShift88_valid
  · exact depthFiveADPBQColumnShift89_valid
  · exact depthFiveADPBQColumnShift90_valid
  · exact depthFiveADPBQColumnShift91_valid
  · exact depthFiveADPBQColumnShift92_valid
  · exact depthFiveADPBQColumnShift93_valid
  · exact depthFiveADPBQColumnShift94_valid
  · exact depthFiveADPBQColumnShift95_valid
  · exact depthFiveADPBQColumnShift96_valid
  · exact depthFiveADPBQColumnShift97_valid
  · exact depthFiveADPBQColumnShift98_valid
  · exact depthFiveADPBQColumnShift99_valid
  · exact depthFiveADPBQColumnShift100_valid
  · exact depthFiveADPBQColumnShift101_valid
  · exact depthFiveADPBQColumnShift102_valid
  · exact depthFiveADPBQColumnShift103_valid
  · exact depthFiveADPBQColumnShift104_valid
  · exact depthFiveADPBQColumnShift105_valid
  · exact depthFiveADPBQColumnShift106_valid
  · exact depthFiveADPBQColumnShift107_valid
  · exact depthFiveADPBQColumnShift108_valid
  · exact depthFiveADPBQColumnShift109_valid
  · exact depthFiveADPBQColumnShift110_valid
  · exact depthFiveADPBQColumnShift111_valid
  · exact depthFiveADPBQColumnShift112_valid
  · exact depthFiveADPBQColumnShift113_valid
  · exact depthFiveADPBQColumnShift114_valid
  · exact depthFiveADPBQColumnShift115_valid
  · exact depthFiveADPBQColumnShift116_valid
  · exact depthFiveADPBQColumnShift117_valid
  · exact depthFiveADPBQColumnShift118_valid
  · exact depthFiveADPBQColumnShift119_valid
  · exact depthFiveADPBQColumnShift120_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
