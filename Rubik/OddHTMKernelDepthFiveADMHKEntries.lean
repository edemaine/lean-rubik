module

public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart5
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart6
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart7
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart8
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart9
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart10
public import Rubik.OddHTMKernelDepthFiveADMHKEntryCheckPart11
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHKEntry_checked (j : Fin 56) : (depthFiveADMHKEntry j).check depthFiveADMHKBase = true := by
  fin_cases j
  · exact depthFiveADMHKEntry0_checked
  · exact depthFiveADMHKEntry1_checked
  · exact depthFiveADMHKEntry2_checked
  · exact depthFiveADMHKEntry3_checked
  · exact depthFiveADMHKEntry4_checked
  · exact depthFiveADMHKEntry5_checked
  · exact depthFiveADMHKEntry6_checked
  · exact depthFiveADMHKEntry7_checked
  · exact depthFiveADMHKEntry8_checked
  · exact depthFiveADMHKEntry9_checked
  · exact depthFiveADMHKEntry10_checked
  · exact depthFiveADMHKEntry11_checked
  · exact depthFiveADMHKEntry12_checked
  · exact depthFiveADMHKEntry13_checked
  · exact depthFiveADMHKEntry14_checked
  · exact depthFiveADMHKEntry15_checked
  · exact depthFiveADMHKEntry16_checked
  · exact depthFiveADMHKEntry17_checked
  · exact depthFiveADMHKEntry18_checked
  · exact depthFiveADMHKEntry19_checked
  · exact depthFiveADMHKEntry20_checked
  · exact depthFiveADMHKEntry21_checked
  · exact depthFiveADMHKEntry22_checked
  · exact depthFiveADMHKEntry23_checked
  · exact depthFiveADMHKEntry24_checked
  · exact depthFiveADMHKEntry25_checked
  · exact depthFiveADMHKEntry26_checked
  · exact depthFiveADMHKEntry27_checked
  · exact depthFiveADMHKEntry28_checked
  · exact depthFiveADMHKEntry29_checked
  · exact depthFiveADMHKEntry30_checked
  · exact depthFiveADMHKEntry31_checked
  · exact depthFiveADMHKEntry32_checked
  · exact depthFiveADMHKEntry33_checked
  · exact depthFiveADMHKEntry34_checked
  · exact depthFiveADMHKEntry35_checked
  · exact depthFiveADMHKEntry36_checked
  · exact depthFiveADMHKEntry37_checked
  · exact depthFiveADMHKEntry38_checked
  · exact depthFiveADMHKEntry39_checked
  · exact depthFiveADMHKEntry40_checked
  · exact depthFiveADMHKEntry41_checked
  · exact depthFiveADMHKEntry42_checked
  · exact depthFiveADMHKEntry43_checked
  · exact depthFiveADMHKEntry44_checked
  · exact depthFiveADMHKEntry45_checked
  · exact depthFiveADMHKEntry46_checked
  · exact depthFiveADMHKEntry47_checked
  · exact depthFiveADMHKEntry48_checked
  · exact depthFiveADMHKEntry49_checked
  · exact depthFiveADMHKEntry50_checked
  · exact depthFiveADMHKEntry51_checked
  · exact depthFiveADMHKEntry52_checked
  · exact depthFiveADMHKEntry53_checked
  · exact depthFiveADMHKEntry54_checked
  · exact depthFiveADMHKEntry55_checked

private theorem depthFiveADMHKCornerImage_eq (j : Fin 56) :
    depthFiveADMHKCornerImage j = cornerAdjustmentImages (depthFiveADMHKEntry j).shift := by
  fin_cases j
  · exact depthFiveADMHKCornerImage0_eq
  · exact depthFiveADMHKCornerImage1_eq
  · exact depthFiveADMHKCornerImage2_eq
  · exact depthFiveADMHKCornerImage3_eq
  · exact depthFiveADMHKCornerImage4_eq
  · exact depthFiveADMHKCornerImage5_eq
  · exact depthFiveADMHKCornerImage6_eq
  · exact depthFiveADMHKCornerImage7_eq
  · exact depthFiveADMHKCornerImage8_eq
  · exact depthFiveADMHKCornerImage9_eq
  · exact depthFiveADMHKCornerImage10_eq
  · exact depthFiveADMHKCornerImage11_eq
  · exact depthFiveADMHKCornerImage12_eq
  · exact depthFiveADMHKCornerImage13_eq
  · exact depthFiveADMHKCornerImage14_eq
  · exact depthFiveADMHKCornerImage15_eq
  · exact depthFiveADMHKCornerImage16_eq
  · exact depthFiveADMHKCornerImage17_eq
  · exact depthFiveADMHKCornerImage18_eq
  · exact depthFiveADMHKCornerImage19_eq
  · exact depthFiveADMHKCornerImage20_eq
  · exact depthFiveADMHKCornerImage21_eq
  · exact depthFiveADMHKCornerImage22_eq
  · exact depthFiveADMHKCornerImage23_eq
  · exact depthFiveADMHKCornerImage24_eq
  · exact depthFiveADMHKCornerImage25_eq
  · exact depthFiveADMHKCornerImage26_eq
  · exact depthFiveADMHKCornerImage27_eq
  · exact depthFiveADMHKCornerImage28_eq
  · exact depthFiveADMHKCornerImage29_eq
  · exact depthFiveADMHKCornerImage30_eq
  · exact depthFiveADMHKCornerImage31_eq
  · exact depthFiveADMHKCornerImage32_eq
  · exact depthFiveADMHKCornerImage33_eq
  · exact depthFiveADMHKCornerImage34_eq
  · exact depthFiveADMHKCornerImage35_eq
  · exact depthFiveADMHKCornerImage36_eq
  · exact depthFiveADMHKCornerImage37_eq
  · exact depthFiveADMHKCornerImage38_eq
  · exact depthFiveADMHKCornerImage39_eq
  · exact depthFiveADMHKCornerImage40_eq
  · exact depthFiveADMHKCornerImage41_eq
  · exact depthFiveADMHKCornerImage42_eq
  · exact depthFiveADMHKCornerImage43_eq
  · exact depthFiveADMHKCornerImage44_eq
  · exact depthFiveADMHKCornerImage45_eq
  · exact depthFiveADMHKCornerImage46_eq
  · exact depthFiveADMHKCornerImage47_eq
  · exact depthFiveADMHKCornerImage48_eq
  · exact depthFiveADMHKCornerImage49_eq
  · exact depthFiveADMHKCornerImage50_eq
  · exact depthFiveADMHKCornerImage51_eq
  · exact depthFiveADMHKCornerImage52_eq
  · exact depthFiveADMHKCornerImage53_eq
  · exact depthFiveADMHKCornerImage54_eq
  · exact depthFiveADMHKCornerImage55_eq

theorem depthFiveADMHKCornerImage_correct (j : Fin 56) (k : Fin 8) :
    (depthFiveADMHKCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveADMHKEntry j).shift) k := by
  rw [depthFiveADMHKCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
