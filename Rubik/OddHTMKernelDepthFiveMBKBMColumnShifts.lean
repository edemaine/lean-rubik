module

public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveMBKBMColumnShiftPart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMBKBMColumnShift (j : Fin 36) : RawColumnRoute :=
  (#v[depthFiveMBKBMColumnShift0, depthFiveMBKBMColumnShift1, depthFiveMBKBMColumnShift2, depthFiveMBKBMColumnShift3, depthFiveMBKBMColumnShift4, depthFiveMBKBMColumnShift5, depthFiveMBKBMColumnShift6, depthFiveMBKBMColumnShift7, depthFiveMBKBMColumnShift8, depthFiveMBKBMColumnShift9, depthFiveMBKBMColumnShift10, depthFiveMBKBMColumnShift11, depthFiveMBKBMColumnShift12, depthFiveMBKBMColumnShift13, depthFiveMBKBMColumnShift14, depthFiveMBKBMColumnShift15, depthFiveMBKBMColumnShift16, depthFiveMBKBMColumnShift17, depthFiveMBKBMColumnShift18, depthFiveMBKBMColumnShift19, depthFiveMBKBMColumnShift20, depthFiveMBKBMColumnShift21, depthFiveMBKBMColumnShift22, depthFiveMBKBMColumnShift23, depthFiveMBKBMColumnShift24, depthFiveMBKBMColumnShift25, depthFiveMBKBMColumnShift26, depthFiveMBKBMColumnShift27, depthFiveMBKBMColumnShift28, depthFiveMBKBMColumnShift29, depthFiveMBKBMColumnShift30, depthFiveMBKBMColumnShift31, depthFiveMBKBMColumnShift32, depthFiveMBKBMColumnShift33, depthFiveMBKBMColumnShift34, depthFiveMBKBMColumnShift35])[j.val]

theorem depthFiveMBKBMColumnShift_valid (j : Fin 36) :
    (depthFiveMBKBMColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMBKBMEntry j).shift)) := by
  fin_cases j
  · exact depthFiveMBKBMColumnShift0_valid
  · exact depthFiveMBKBMColumnShift1_valid
  · exact depthFiveMBKBMColumnShift2_valid
  · exact depthFiveMBKBMColumnShift3_valid
  · exact depthFiveMBKBMColumnShift4_valid
  · exact depthFiveMBKBMColumnShift5_valid
  · exact depthFiveMBKBMColumnShift6_valid
  · exact depthFiveMBKBMColumnShift7_valid
  · exact depthFiveMBKBMColumnShift8_valid
  · exact depthFiveMBKBMColumnShift9_valid
  · exact depthFiveMBKBMColumnShift10_valid
  · exact depthFiveMBKBMColumnShift11_valid
  · exact depthFiveMBKBMColumnShift12_valid
  · exact depthFiveMBKBMColumnShift13_valid
  · exact depthFiveMBKBMColumnShift14_valid
  · exact depthFiveMBKBMColumnShift15_valid
  · exact depthFiveMBKBMColumnShift16_valid
  · exact depthFiveMBKBMColumnShift17_valid
  · exact depthFiveMBKBMColumnShift18_valid
  · exact depthFiveMBKBMColumnShift19_valid
  · exact depthFiveMBKBMColumnShift20_valid
  · exact depthFiveMBKBMColumnShift21_valid
  · exact depthFiveMBKBMColumnShift22_valid
  · exact depthFiveMBKBMColumnShift23_valid
  · exact depthFiveMBKBMColumnShift24_valid
  · exact depthFiveMBKBMColumnShift25_valid
  · exact depthFiveMBKBMColumnShift26_valid
  · exact depthFiveMBKBMColumnShift27_valid
  · exact depthFiveMBKBMColumnShift28_valid
  · exact depthFiveMBKBMColumnShift29_valid
  · exact depthFiveMBKBMColumnShift30_valid
  · exact depthFiveMBKBMColumnShift31_valid
  · exact depthFiveMBKBMColumnShift32_valid
  · exact depthFiveMBKBMColumnShift33_valid
  · exact depthFiveMBKBMColumnShift34_valid
  · exact depthFiveMBKBMColumnShift35_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
