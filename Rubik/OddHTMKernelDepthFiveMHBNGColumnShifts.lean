module

public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveMHBNGColumnShiftPart8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGColumnShift (j : Fin 42) : RawColumnRoute :=
  (#v[depthFiveMHBNGColumnShift0, depthFiveMHBNGColumnShift1, depthFiveMHBNGColumnShift2, depthFiveMHBNGColumnShift3, depthFiveMHBNGColumnShift4, depthFiveMHBNGColumnShift5, depthFiveMHBNGColumnShift6, depthFiveMHBNGColumnShift7, depthFiveMHBNGColumnShift8, depthFiveMHBNGColumnShift9, depthFiveMHBNGColumnShift10, depthFiveMHBNGColumnShift11, depthFiveMHBNGColumnShift12, depthFiveMHBNGColumnShift13, depthFiveMHBNGColumnShift14, depthFiveMHBNGColumnShift15, depthFiveMHBNGColumnShift16, depthFiveMHBNGColumnShift17, depthFiveMHBNGColumnShift18, depthFiveMHBNGColumnShift19, depthFiveMHBNGColumnShift20, depthFiveMHBNGColumnShift21, depthFiveMHBNGColumnShift22, depthFiveMHBNGColumnShift23, depthFiveMHBNGColumnShift24, depthFiveMHBNGColumnShift25, depthFiveMHBNGColumnShift26, depthFiveMHBNGColumnShift27, depthFiveMHBNGColumnShift28, depthFiveMHBNGColumnShift29, depthFiveMHBNGColumnShift30, depthFiveMHBNGColumnShift31, depthFiveMHBNGColumnShift32, depthFiveMHBNGColumnShift33, depthFiveMHBNGColumnShift34, depthFiveMHBNGColumnShift35, depthFiveMHBNGColumnShift36, depthFiveMHBNGColumnShift37, depthFiveMHBNGColumnShift38, depthFiveMHBNGColumnShift39, depthFiveMHBNGColumnShift40, depthFiveMHBNGColumnShift41])[j.val]

theorem depthFiveMHBNGColumnShift_valid (j : Fin 42) :
    (depthFiveMHBNGColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMHBNGEntry j).shift)) := by
  fin_cases j
  · exact depthFiveMHBNGColumnShift0_valid
  · exact depthFiveMHBNGColumnShift1_valid
  · exact depthFiveMHBNGColumnShift2_valid
  · exact depthFiveMHBNGColumnShift3_valid
  · exact depthFiveMHBNGColumnShift4_valid
  · exact depthFiveMHBNGColumnShift5_valid
  · exact depthFiveMHBNGColumnShift6_valid
  · exact depthFiveMHBNGColumnShift7_valid
  · exact depthFiveMHBNGColumnShift8_valid
  · exact depthFiveMHBNGColumnShift9_valid
  · exact depthFiveMHBNGColumnShift10_valid
  · exact depthFiveMHBNGColumnShift11_valid
  · exact depthFiveMHBNGColumnShift12_valid
  · exact depthFiveMHBNGColumnShift13_valid
  · exact depthFiveMHBNGColumnShift14_valid
  · exact depthFiveMHBNGColumnShift15_valid
  · exact depthFiveMHBNGColumnShift16_valid
  · exact depthFiveMHBNGColumnShift17_valid
  · exact depthFiveMHBNGColumnShift18_valid
  · exact depthFiveMHBNGColumnShift19_valid
  · exact depthFiveMHBNGColumnShift20_valid
  · exact depthFiveMHBNGColumnShift21_valid
  · exact depthFiveMHBNGColumnShift22_valid
  · exact depthFiveMHBNGColumnShift23_valid
  · exact depthFiveMHBNGColumnShift24_valid
  · exact depthFiveMHBNGColumnShift25_valid
  · exact depthFiveMHBNGColumnShift26_valid
  · exact depthFiveMHBNGColumnShift27_valid
  · exact depthFiveMHBNGColumnShift28_valid
  · exact depthFiveMHBNGColumnShift29_valid
  · exact depthFiveMHBNGColumnShift30_valid
  · exact depthFiveMHBNGColumnShift31_valid
  · exact depthFiveMHBNGColumnShift32_valid
  · exact depthFiveMHBNGColumnShift33_valid
  · exact depthFiveMHBNGColumnShift34_valid
  · exact depthFiveMHBNGColumnShift35_valid
  · exact depthFiveMHBNGColumnShift36_valid
  · exact depthFiveMHBNGColumnShift37_valid
  · exact depthFiveMHBNGColumnShift38_valid
  · exact depthFiveMHBNGColumnShift39_valid
  · exact depthFiveMHBNGColumnShift40_valid
  · exact depthFiveMHBNGColumnShift41_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
