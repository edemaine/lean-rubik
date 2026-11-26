module

public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart8
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart9
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart10
public import Rubik.OddHTMKernelDepthFiveADMHKColumnShiftPart11
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHKColumnShift (j : Fin 56) : RawColumnRoute :=
  (#v[depthFiveADMHKColumnShift0, depthFiveADMHKColumnShift1, depthFiveADMHKColumnShift2, depthFiveADMHKColumnShift3, depthFiveADMHKColumnShift4, depthFiveADMHKColumnShift5, depthFiveADMHKColumnShift6, depthFiveADMHKColumnShift7, depthFiveADMHKColumnShift8, depthFiveADMHKColumnShift9, depthFiveADMHKColumnShift10, depthFiveADMHKColumnShift11, depthFiveADMHKColumnShift12, depthFiveADMHKColumnShift13, depthFiveADMHKColumnShift14, depthFiveADMHKColumnShift15, depthFiveADMHKColumnShift16, depthFiveADMHKColumnShift17, depthFiveADMHKColumnShift18, depthFiveADMHKColumnShift19, depthFiveADMHKColumnShift20, depthFiveADMHKColumnShift21, depthFiveADMHKColumnShift22, depthFiveADMHKColumnShift23, depthFiveADMHKColumnShift24, depthFiveADMHKColumnShift25, depthFiveADMHKColumnShift26, depthFiveADMHKColumnShift27, depthFiveADMHKColumnShift28, depthFiveADMHKColumnShift29, depthFiveADMHKColumnShift30, depthFiveADMHKColumnShift31, depthFiveADMHKColumnShift32, depthFiveADMHKColumnShift33, depthFiveADMHKColumnShift34, depthFiveADMHKColumnShift35, depthFiveADMHKColumnShift36, depthFiveADMHKColumnShift37, depthFiveADMHKColumnShift38, depthFiveADMHKColumnShift39, depthFiveADMHKColumnShift40, depthFiveADMHKColumnShift41, depthFiveADMHKColumnShift42, depthFiveADMHKColumnShift43, depthFiveADMHKColumnShift44, depthFiveADMHKColumnShift45, depthFiveADMHKColumnShift46, depthFiveADMHKColumnShift47, depthFiveADMHKColumnShift48, depthFiveADMHKColumnShift49, depthFiveADMHKColumnShift50, depthFiveADMHKColumnShift51, depthFiveADMHKColumnShift52, depthFiveADMHKColumnShift53, depthFiveADMHKColumnShift54, depthFiveADMHKColumnShift55])[j.val]

theorem depthFiveADMHKColumnShift_valid (j : Fin 56) :
    (depthFiveADMHKColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveADMHKEntry j).shift)) := by
  fin_cases j
  · exact depthFiveADMHKColumnShift0_valid
  · exact depthFiveADMHKColumnShift1_valid
  · exact depthFiveADMHKColumnShift2_valid
  · exact depthFiveADMHKColumnShift3_valid
  · exact depthFiveADMHKColumnShift4_valid
  · exact depthFiveADMHKColumnShift5_valid
  · exact depthFiveADMHKColumnShift6_valid
  · exact depthFiveADMHKColumnShift7_valid
  · exact depthFiveADMHKColumnShift8_valid
  · exact depthFiveADMHKColumnShift9_valid
  · exact depthFiveADMHKColumnShift10_valid
  · exact depthFiveADMHKColumnShift11_valid
  · exact depthFiveADMHKColumnShift12_valid
  · exact depthFiveADMHKColumnShift13_valid
  · exact depthFiveADMHKColumnShift14_valid
  · exact depthFiveADMHKColumnShift15_valid
  · exact depthFiveADMHKColumnShift16_valid
  · exact depthFiveADMHKColumnShift17_valid
  · exact depthFiveADMHKColumnShift18_valid
  · exact depthFiveADMHKColumnShift19_valid
  · exact depthFiveADMHKColumnShift20_valid
  · exact depthFiveADMHKColumnShift21_valid
  · exact depthFiveADMHKColumnShift22_valid
  · exact depthFiveADMHKColumnShift23_valid
  · exact depthFiveADMHKColumnShift24_valid
  · exact depthFiveADMHKColumnShift25_valid
  · exact depthFiveADMHKColumnShift26_valid
  · exact depthFiveADMHKColumnShift27_valid
  · exact depthFiveADMHKColumnShift28_valid
  · exact depthFiveADMHKColumnShift29_valid
  · exact depthFiveADMHKColumnShift30_valid
  · exact depthFiveADMHKColumnShift31_valid
  · exact depthFiveADMHKColumnShift32_valid
  · exact depthFiveADMHKColumnShift33_valid
  · exact depthFiveADMHKColumnShift34_valid
  · exact depthFiveADMHKColumnShift35_valid
  · exact depthFiveADMHKColumnShift36_valid
  · exact depthFiveADMHKColumnShift37_valid
  · exact depthFiveADMHKColumnShift38_valid
  · exact depthFiveADMHKColumnShift39_valid
  · exact depthFiveADMHKColumnShift40_valid
  · exact depthFiveADMHKColumnShift41_valid
  · exact depthFiveADMHKColumnShift42_valid
  · exact depthFiveADMHKColumnShift43_valid
  · exact depthFiveADMHKColumnShift44_valid
  · exact depthFiveADMHKColumnShift45_valid
  · exact depthFiveADMHKColumnShift46_valid
  · exact depthFiveADMHKColumnShift47_valid
  · exact depthFiveADMHKColumnShift48_valid
  · exact depthFiveADMHKColumnShift49_valid
  · exact depthFiveADMHKColumnShift50_valid
  · exact depthFiveADMHKColumnShift51_valid
  · exact depthFiveADMHKColumnShift52_valid
  · exact depthFiveADMHKColumnShift53_valid
  · exact depthFiveADMHKColumnShift54_valid
  · exact depthFiveADMHKColumnShift55_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
