module

public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart0
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart1
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart2
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart3
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart4
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart5
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart6
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart7
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart8
public import Rubik.OddHTMKernelDepthFiveMHNGColumnShiftPart9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGColumnShift (j : Fin 46) : RawColumnRoute :=
  (#v[depthFiveMHNGColumnShift0, depthFiveMHNGColumnShift1, depthFiveMHNGColumnShift2, depthFiveMHNGColumnShift3, depthFiveMHNGColumnShift4, depthFiveMHNGColumnShift5, depthFiveMHNGColumnShift6, depthFiveMHNGColumnShift7, depthFiveMHNGColumnShift8, depthFiveMHNGColumnShift9, depthFiveMHNGColumnShift10, depthFiveMHNGColumnShift11, depthFiveMHNGColumnShift12, depthFiveMHNGColumnShift13, depthFiveMHNGColumnShift14, depthFiveMHNGColumnShift15, depthFiveMHNGColumnShift16, depthFiveMHNGColumnShift17, depthFiveMHNGColumnShift18, depthFiveMHNGColumnShift19, depthFiveMHNGColumnShift20, depthFiveMHNGColumnShift21, depthFiveMHNGColumnShift22, depthFiveMHNGColumnShift23, depthFiveMHNGColumnShift24, depthFiveMHNGColumnShift25, depthFiveMHNGColumnShift26, depthFiveMHNGColumnShift27, depthFiveMHNGColumnShift28, depthFiveMHNGColumnShift29, depthFiveMHNGColumnShift30, depthFiveMHNGColumnShift31, depthFiveMHNGColumnShift32, depthFiveMHNGColumnShift33, depthFiveMHNGColumnShift34, depthFiveMHNGColumnShift35, depthFiveMHNGColumnShift36, depthFiveMHNGColumnShift37, depthFiveMHNGColumnShift38, depthFiveMHNGColumnShift39, depthFiveMHNGColumnShift40, depthFiveMHNGColumnShift41, depthFiveMHNGColumnShift42, depthFiveMHNGColumnShift43, depthFiveMHNGColumnShift44, depthFiveMHNGColumnShift45])[j.val]

theorem depthFiveMHNGColumnShift_valid (j : Fin 46) :
    (depthFiveMHNGColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMHNGShift j))) := by
  fin_cases j
  · exact depthFiveMHNGColumnShift0_valid
  · exact depthFiveMHNGColumnShift1_valid
  · exact depthFiveMHNGColumnShift2_valid
  · exact depthFiveMHNGColumnShift3_valid
  · exact depthFiveMHNGColumnShift4_valid
  · exact depthFiveMHNGColumnShift5_valid
  · exact depthFiveMHNGColumnShift6_valid
  · exact depthFiveMHNGColumnShift7_valid
  · exact depthFiveMHNGColumnShift8_valid
  · exact depthFiveMHNGColumnShift9_valid
  · exact depthFiveMHNGColumnShift10_valid
  · exact depthFiveMHNGColumnShift11_valid
  · exact depthFiveMHNGColumnShift12_valid
  · exact depthFiveMHNGColumnShift13_valid
  · exact depthFiveMHNGColumnShift14_valid
  · exact depthFiveMHNGColumnShift15_valid
  · exact depthFiveMHNGColumnShift16_valid
  · exact depthFiveMHNGColumnShift17_valid
  · exact depthFiveMHNGColumnShift18_valid
  · exact depthFiveMHNGColumnShift19_valid
  · exact depthFiveMHNGColumnShift20_valid
  · exact depthFiveMHNGColumnShift21_valid
  · exact depthFiveMHNGColumnShift22_valid
  · exact depthFiveMHNGColumnShift23_valid
  · exact depthFiveMHNGColumnShift24_valid
  · exact depthFiveMHNGColumnShift25_valid
  · exact depthFiveMHNGColumnShift26_valid
  · exact depthFiveMHNGColumnShift27_valid
  · exact depthFiveMHNGColumnShift28_valid
  · exact depthFiveMHNGColumnShift29_valid
  · exact depthFiveMHNGColumnShift30_valid
  · exact depthFiveMHNGColumnShift31_valid
  · exact depthFiveMHNGColumnShift32_valid
  · exact depthFiveMHNGColumnShift33_valid
  · exact depthFiveMHNGColumnShift34_valid
  · exact depthFiveMHNGColumnShift35_valid
  · exact depthFiveMHNGColumnShift36_valid
  · exact depthFiveMHNGColumnShift37_valid
  · exact depthFiveMHNGColumnShift38_valid
  · exact depthFiveMHNGColumnShift39_valid
  · exact depthFiveMHNGColumnShift40_valid
  · exact depthFiveMHNGColumnShift41_valid
  · exact depthFiveMHNGColumnShift42_valid
  · exact depthFiveMHNGColumnShift43_valid
  · exact depthFiveMHNGColumnShift44_valid
  · exact depthFiveMHNGColumnShift45_valid

theorem depthFiveMHNGCornerImage_correct (j : Fin 46) (k : Fin 8) :
    (depthFiveMHNGCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveMHNGShift j)) k := by
  fin_cases j
  · exact depthFiveMHNGCornerImage0_correct k
  · exact depthFiveMHNGCornerImage1_correct k
  · exact depthFiveMHNGCornerImage2_correct k
  · exact depthFiveMHNGCornerImage3_correct k
  · exact depthFiveMHNGCornerImage4_correct k
  · exact depthFiveMHNGCornerImage5_correct k
  · exact depthFiveMHNGCornerImage6_correct k
  · exact depthFiveMHNGCornerImage7_correct k
  · exact depthFiveMHNGCornerImage8_correct k
  · exact depthFiveMHNGCornerImage9_correct k
  · exact depthFiveMHNGCornerImage10_correct k
  · exact depthFiveMHNGCornerImage11_correct k
  · exact depthFiveMHNGCornerImage12_correct k
  · exact depthFiveMHNGCornerImage13_correct k
  · exact depthFiveMHNGCornerImage14_correct k
  · exact depthFiveMHNGCornerImage15_correct k
  · exact depthFiveMHNGCornerImage16_correct k
  · exact depthFiveMHNGCornerImage17_correct k
  · exact depthFiveMHNGCornerImage18_correct k
  · exact depthFiveMHNGCornerImage19_correct k
  · exact depthFiveMHNGCornerImage20_correct k
  · exact depthFiveMHNGCornerImage21_correct k
  · exact depthFiveMHNGCornerImage22_correct k
  · exact depthFiveMHNGCornerImage23_correct k
  · exact depthFiveMHNGCornerImage24_correct k
  · exact depthFiveMHNGCornerImage25_correct k
  · exact depthFiveMHNGCornerImage26_correct k
  · exact depthFiveMHNGCornerImage27_correct k
  · exact depthFiveMHNGCornerImage28_correct k
  · exact depthFiveMHNGCornerImage29_correct k
  · exact depthFiveMHNGCornerImage30_correct k
  · exact depthFiveMHNGCornerImage31_correct k
  · exact depthFiveMHNGCornerImage32_correct k
  · exact depthFiveMHNGCornerImage33_correct k
  · exact depthFiveMHNGCornerImage34_correct k
  · exact depthFiveMHNGCornerImage35_correct k
  · exact depthFiveMHNGCornerImage36_correct k
  · exact depthFiveMHNGCornerImage37_correct k
  · exact depthFiveMHNGCornerImage38_correct k
  · exact depthFiveMHNGCornerImage39_correct k
  · exact depthFiveMHNGCornerImage40_correct k
  · exact depthFiveMHNGCornerImage41_correct k
  · exact depthFiveMHNGCornerImage42_correct k
  · exact depthFiveMHNGCornerImage43_correct k
  · exact depthFiveMHNGCornerImage44_correct k
  · exact depthFiveMHNGCornerImage45_correct k

theorem depthFiveMHNGEntry_checked (j : Fin 46) (i : Fin 3) :
    (depthFiveMHNGEntry i j).check (depthFiveMHNGBase i) = true := by
  fin_cases j
  · exact depthFiveMHNGEntry0_checked i
  · exact depthFiveMHNGEntry1_checked i
  · exact depthFiveMHNGEntry2_checked i
  · exact depthFiveMHNGEntry3_checked i
  · exact depthFiveMHNGEntry4_checked i
  · exact depthFiveMHNGEntry5_checked i
  · exact depthFiveMHNGEntry6_checked i
  · exact depthFiveMHNGEntry7_checked i
  · exact depthFiveMHNGEntry8_checked i
  · exact depthFiveMHNGEntry9_checked i
  · exact depthFiveMHNGEntry10_checked i
  · exact depthFiveMHNGEntry11_checked i
  · exact depthFiveMHNGEntry12_checked i
  · exact depthFiveMHNGEntry13_checked i
  · exact depthFiveMHNGEntry14_checked i
  · exact depthFiveMHNGEntry15_checked i
  · exact depthFiveMHNGEntry16_checked i
  · exact depthFiveMHNGEntry17_checked i
  · exact depthFiveMHNGEntry18_checked i
  · exact depthFiveMHNGEntry19_checked i
  · exact depthFiveMHNGEntry20_checked i
  · exact depthFiveMHNGEntry21_checked i
  · exact depthFiveMHNGEntry22_checked i
  · exact depthFiveMHNGEntry23_checked i
  · exact depthFiveMHNGEntry24_checked i
  · exact depthFiveMHNGEntry25_checked i
  · exact depthFiveMHNGEntry26_checked i
  · exact depthFiveMHNGEntry27_checked i
  · exact depthFiveMHNGEntry28_checked i
  · exact depthFiveMHNGEntry29_checked i
  · exact depthFiveMHNGEntry30_checked i
  · exact depthFiveMHNGEntry31_checked i
  · exact depthFiveMHNGEntry32_checked i
  · exact depthFiveMHNGEntry33_checked i
  · exact depthFiveMHNGEntry34_checked i
  · exact depthFiveMHNGEntry35_checked i
  · exact depthFiveMHNGEntry36_checked i
  · exact depthFiveMHNGEntry37_checked i
  · exact depthFiveMHNGEntry38_checked i
  · exact depthFiveMHNGEntry39_checked i
  · exact depthFiveMHNGEntry40_checked i
  · exact depthFiveMHNGEntry41_checked i
  · exact depthFiveMHNGEntry42_checked i
  · exact depthFiveMHNGEntry43_checked i
  · exact depthFiveMHNGEntry44_checked i
  · exact depthFiveMHNGEntry45_checked i

theorem depthFiveMHNGEntry_fit (j : Fin 46) (i : Fin 3) :
    (depthFiveMHNGEntry i j).moves.length + depthFiveMHNGRadius j ≤ 20 := by
  fin_cases j
  · exact depthFiveMHNGEntry0_fit i
  · exact depthFiveMHNGEntry1_fit i
  · exact depthFiveMHNGEntry2_fit i
  · exact depthFiveMHNGEntry3_fit i
  · exact depthFiveMHNGEntry4_fit i
  · exact depthFiveMHNGEntry5_fit i
  · exact depthFiveMHNGEntry6_fit i
  · exact depthFiveMHNGEntry7_fit i
  · exact depthFiveMHNGEntry8_fit i
  · exact depthFiveMHNGEntry9_fit i
  · exact depthFiveMHNGEntry10_fit i
  · exact depthFiveMHNGEntry11_fit i
  · exact depthFiveMHNGEntry12_fit i
  · exact depthFiveMHNGEntry13_fit i
  · exact depthFiveMHNGEntry14_fit i
  · exact depthFiveMHNGEntry15_fit i
  · exact depthFiveMHNGEntry16_fit i
  · exact depthFiveMHNGEntry17_fit i
  · exact depthFiveMHNGEntry18_fit i
  · exact depthFiveMHNGEntry19_fit i
  · exact depthFiveMHNGEntry20_fit i
  · exact depthFiveMHNGEntry21_fit i
  · exact depthFiveMHNGEntry22_fit i
  · exact depthFiveMHNGEntry23_fit i
  · exact depthFiveMHNGEntry24_fit i
  · exact depthFiveMHNGEntry25_fit i
  · exact depthFiveMHNGEntry26_fit i
  · exact depthFiveMHNGEntry27_fit i
  · exact depthFiveMHNGEntry28_fit i
  · exact depthFiveMHNGEntry29_fit i
  · exact depthFiveMHNGEntry30_fit i
  · exact depthFiveMHNGEntry31_fit i
  · exact depthFiveMHNGEntry32_fit i
  · exact depthFiveMHNGEntry33_fit i
  · exact depthFiveMHNGEntry34_fit i
  · exact depthFiveMHNGEntry35_fit i
  · exact depthFiveMHNGEntry36_fit i
  · exact depthFiveMHNGEntry37_fit i
  · exact depthFiveMHNGEntry38_fit i
  · exact depthFiveMHNGEntry39_fit i
  · exact depthFiveMHNGEntry40_fit i
  · exact depthFiveMHNGEntry41_fit i
  · exact depthFiveMHNGEntry42_fit i
  · exact depthFiveMHNGEntry43_fit i
  · exact depthFiveMHNGEntry44_fit i
  · exact depthFiveMHNGEntry45_fit i

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
