module

public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveADMHPColumnShiftPart5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPColumnShift (j : Fin 27) : RawColumnRoute :=
  (#v[depthFiveADMHPColumnShift0, depthFiveADMHPColumnShift1, depthFiveADMHPColumnShift2, depthFiveADMHPColumnShift3, depthFiveADMHPColumnShift4, depthFiveADMHPColumnShift5, depthFiveADMHPColumnShift6, depthFiveADMHPColumnShift7, depthFiveADMHPColumnShift8, depthFiveADMHPColumnShift9, depthFiveADMHPColumnShift10, depthFiveADMHPColumnShift11, depthFiveADMHPColumnShift12, depthFiveADMHPColumnShift13, depthFiveADMHPColumnShift14, depthFiveADMHPColumnShift15, depthFiveADMHPColumnShift16, depthFiveADMHPColumnShift17, depthFiveADMHPColumnShift18, depthFiveADMHPColumnShift19, depthFiveADMHPColumnShift20, depthFiveADMHPColumnShift21, depthFiveADMHPColumnShift22, depthFiveADMHPColumnShift23, depthFiveADMHPColumnShift24, depthFiveADMHPColumnShift25, depthFiveADMHPColumnShift26])[j.val]

theorem depthFiveADMHPColumnShift_valid (j : Fin 27) :
    (depthFiveADMHPColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveADMHPEntry j).shift)) := by
  fin_cases j
  · exact depthFiveADMHPColumnShift0_valid
  · exact depthFiveADMHPColumnShift1_valid
  · exact depthFiveADMHPColumnShift2_valid
  · exact depthFiveADMHPColumnShift3_valid
  · exact depthFiveADMHPColumnShift4_valid
  · exact depthFiveADMHPColumnShift5_valid
  · exact depthFiveADMHPColumnShift6_valid
  · exact depthFiveADMHPColumnShift7_valid
  · exact depthFiveADMHPColumnShift8_valid
  · exact depthFiveADMHPColumnShift9_valid
  · exact depthFiveADMHPColumnShift10_valid
  · exact depthFiveADMHPColumnShift11_valid
  · exact depthFiveADMHPColumnShift12_valid
  · exact depthFiveADMHPColumnShift13_valid
  · exact depthFiveADMHPColumnShift14_valid
  · exact depthFiveADMHPColumnShift15_valid
  · exact depthFiveADMHPColumnShift16_valid
  · exact depthFiveADMHPColumnShift17_valid
  · exact depthFiveADMHPColumnShift18_valid
  · exact depthFiveADMHPColumnShift19_valid
  · exact depthFiveADMHPColumnShift20_valid
  · exact depthFiveADMHPColumnShift21_valid
  · exact depthFiveADMHPColumnShift22_valid
  · exact depthFiveADMHPColumnShift23_valid
  · exact depthFiveADMHPColumnShift24_valid
  · exact depthFiveADMHPColumnShift25_valid
  · exact depthFiveADMHPColumnShift26_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
