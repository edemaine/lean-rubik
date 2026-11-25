module

public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveADMBKColumnShiftPart5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMBKColumnShift (j : Fin 30) : RawColumnRoute :=
  (#v[depthFiveADMBKColumnShift0, depthFiveADMBKColumnShift1, depthFiveADMBKColumnShift2, depthFiveADMBKColumnShift3, depthFiveADMBKColumnShift4, depthFiveADMBKColumnShift5, depthFiveADMBKColumnShift6, depthFiveADMBKColumnShift7, depthFiveADMBKColumnShift8, depthFiveADMBKColumnShift9, depthFiveADMBKColumnShift10, depthFiveADMBKColumnShift11, depthFiveADMBKColumnShift12, depthFiveADMBKColumnShift13, depthFiveADMBKColumnShift14, depthFiveADMBKColumnShift15, depthFiveADMBKColumnShift16, depthFiveADMBKColumnShift17, depthFiveADMBKColumnShift18, depthFiveADMBKColumnShift19, depthFiveADMBKColumnShift20, depthFiveADMBKColumnShift21, depthFiveADMBKColumnShift22, depthFiveADMBKColumnShift23, depthFiveADMBKColumnShift24, depthFiveADMBKColumnShift25, depthFiveADMBKColumnShift26, depthFiveADMBKColumnShift27, depthFiveADMBKColumnShift28, depthFiveADMBKColumnShift29])[j.val]

theorem depthFiveADMBKColumnShift_valid (j : Fin 30) :
    (depthFiveADMBKColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveADMBKEntry j).shift)) := by
  fin_cases j
  · exact depthFiveADMBKColumnShift0_valid
  · exact depthFiveADMBKColumnShift1_valid
  · exact depthFiveADMBKColumnShift2_valid
  · exact depthFiveADMBKColumnShift3_valid
  · exact depthFiveADMBKColumnShift4_valid
  · exact depthFiveADMBKColumnShift5_valid
  · exact depthFiveADMBKColumnShift6_valid
  · exact depthFiveADMBKColumnShift7_valid
  · exact depthFiveADMBKColumnShift8_valid
  · exact depthFiveADMBKColumnShift9_valid
  · exact depthFiveADMBKColumnShift10_valid
  · exact depthFiveADMBKColumnShift11_valid
  · exact depthFiveADMBKColumnShift12_valid
  · exact depthFiveADMBKColumnShift13_valid
  · exact depthFiveADMBKColumnShift14_valid
  · exact depthFiveADMBKColumnShift15_valid
  · exact depthFiveADMBKColumnShift16_valid
  · exact depthFiveADMBKColumnShift17_valid
  · exact depthFiveADMBKColumnShift18_valid
  · exact depthFiveADMBKColumnShift19_valid
  · exact depthFiveADMBKColumnShift20_valid
  · exact depthFiveADMBKColumnShift21_valid
  · exact depthFiveADMBKColumnShift22_valid
  · exact depthFiveADMBKColumnShift23_valid
  · exact depthFiveADMBKColumnShift24_valid
  · exact depthFiveADMBKColumnShift25_valid
  · exact depthFiveADMBKColumnShift26_valid
  · exact depthFiveADMBKColumnShift27_valid
  · exact depthFiveADMBKColumnShift28_valid
  · exact depthFiveADMBKColumnShift29_valid

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
