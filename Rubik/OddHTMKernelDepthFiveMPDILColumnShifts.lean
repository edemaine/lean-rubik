module

public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart8
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart9
public import Rubik.OddHTMKernelDepthFiveMPDILColumnShiftPart10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMPDILColumnShift (j : Fin 52) : RawColumnRoute :=
  (#v[depthFiveMPDILColumnShift0, depthFiveMPDILColumnShift1, depthFiveMPDILColumnShift2, depthFiveMPDILColumnShift3, depthFiveMPDILColumnShift4, depthFiveMPDILColumnShift5, depthFiveMPDILColumnShift6, depthFiveMPDILColumnShift7, depthFiveMPDILColumnShift8, depthFiveMPDILColumnShift9, depthFiveMPDILColumnShift10, depthFiveMPDILColumnShift11, depthFiveMPDILColumnShift12, depthFiveMPDILColumnShift13, depthFiveMPDILColumnShift14, depthFiveMPDILColumnShift15, depthFiveMPDILColumnShift16, depthFiveMPDILColumnShift17, depthFiveMPDILColumnShift18, depthFiveMPDILColumnShift19, depthFiveMPDILColumnShift20, depthFiveMPDILColumnShift21, depthFiveMPDILColumnShift22, depthFiveMPDILColumnShift23, depthFiveMPDILColumnShift24, depthFiveMPDILColumnShift25, depthFiveMPDILColumnShift26, depthFiveMPDILColumnShift27, depthFiveMPDILColumnShift28, depthFiveMPDILColumnShift29, depthFiveMPDILColumnShift30, depthFiveMPDILColumnShift31, depthFiveMPDILColumnShift32, depthFiveMPDILColumnShift33, depthFiveMPDILColumnShift34, depthFiveMPDILColumnShift35, depthFiveMPDILColumnShift36, depthFiveMPDILColumnShift37, depthFiveMPDILColumnShift38, depthFiveMPDILColumnShift39, depthFiveMPDILColumnShift40, depthFiveMPDILColumnShift41, depthFiveMPDILColumnShift42, depthFiveMPDILColumnShift43, depthFiveMPDILColumnShift44, depthFiveMPDILColumnShift45, depthFiveMPDILColumnShift46, depthFiveMPDILColumnShift47, depthFiveMPDILColumnShift48, depthFiveMPDILColumnShift49, depthFiveMPDILColumnShift50, depthFiveMPDILColumnShift51])[j.val]

theorem depthFiveMPDILColumnShift_valid (j : Fin 52) :
    (depthFiveMPDILColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMPDILEntry j).shift)) := by
  fin_cases j
  · exact depthFiveMPDILColumnShift0_valid
  · exact depthFiveMPDILColumnShift1_valid
  · exact depthFiveMPDILColumnShift2_valid
  · exact depthFiveMPDILColumnShift3_valid
  · exact depthFiveMPDILColumnShift4_valid
  · exact depthFiveMPDILColumnShift5_valid
  · exact depthFiveMPDILColumnShift6_valid
  · exact depthFiveMPDILColumnShift7_valid
  · exact depthFiveMPDILColumnShift8_valid
  · exact depthFiveMPDILColumnShift9_valid
  · exact depthFiveMPDILColumnShift10_valid
  · exact depthFiveMPDILColumnShift11_valid
  · exact depthFiveMPDILColumnShift12_valid
  · exact depthFiveMPDILColumnShift13_valid
  · exact depthFiveMPDILColumnShift14_valid
  · exact depthFiveMPDILColumnShift15_valid
  · exact depthFiveMPDILColumnShift16_valid
  · exact depthFiveMPDILColumnShift17_valid
  · exact depthFiveMPDILColumnShift18_valid
  · exact depthFiveMPDILColumnShift19_valid
  · exact depthFiveMPDILColumnShift20_valid
  · exact depthFiveMPDILColumnShift21_valid
  · exact depthFiveMPDILColumnShift22_valid
  · exact depthFiveMPDILColumnShift23_valid
  · exact depthFiveMPDILColumnShift24_valid
  · exact depthFiveMPDILColumnShift25_valid
  · exact depthFiveMPDILColumnShift26_valid
  · exact depthFiveMPDILColumnShift27_valid
  · exact depthFiveMPDILColumnShift28_valid
  · exact depthFiveMPDILColumnShift29_valid
  · exact depthFiveMPDILColumnShift30_valid
  · exact depthFiveMPDILColumnShift31_valid
  · exact depthFiveMPDILColumnShift32_valid
  · exact depthFiveMPDILColumnShift33_valid
  · exact depthFiveMPDILColumnShift34_valid
  · exact depthFiveMPDILColumnShift35_valid
  · exact depthFiveMPDILColumnShift36_valid
  · exact depthFiveMPDILColumnShift37_valid
  · exact depthFiveMPDILColumnShift38_valid
  · exact depthFiveMPDILColumnShift39_valid
  · exact depthFiveMPDILColumnShift40_valid
  · exact depthFiveMPDILColumnShift41_valid
  · exact depthFiveMPDILColumnShift42_valid
  · exact depthFiveMPDILColumnShift43_valid
  · exact depthFiveMPDILColumnShift44_valid
  · exact depthFiveMPDILColumnShift45_valid
  · exact depthFiveMPDILColumnShift46_valid
  · exact depthFiveMPDILColumnShift47_valid
  · exact depthFiveMPDILColumnShift48_valid
  · exact depthFiveMPDILColumnShift49_valid
  · exact depthFiveMPDILColumnShift50_valid
  · exact depthFiveMPDILColumnShift51_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
