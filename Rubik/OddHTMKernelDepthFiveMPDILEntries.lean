module

public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart5
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart6
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart7
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart8
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart9
public import Rubik.OddHTMKernelDepthFiveMPDILEntryCheckPart10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMPDILEntry_checked (j : Fin 52) : (depthFiveMPDILEntry j).check depthFiveMPDILBase = true := by
  fin_cases j
  · exact depthFiveMPDILEntry0_checked
  · exact depthFiveMPDILEntry1_checked
  · exact depthFiveMPDILEntry2_checked
  · exact depthFiveMPDILEntry3_checked
  · exact depthFiveMPDILEntry4_checked
  · exact depthFiveMPDILEntry5_checked
  · exact depthFiveMPDILEntry6_checked
  · exact depthFiveMPDILEntry7_checked
  · exact depthFiveMPDILEntry8_checked
  · exact depthFiveMPDILEntry9_checked
  · exact depthFiveMPDILEntry10_checked
  · exact depthFiveMPDILEntry11_checked
  · exact depthFiveMPDILEntry12_checked
  · exact depthFiveMPDILEntry13_checked
  · exact depthFiveMPDILEntry14_checked
  · exact depthFiveMPDILEntry15_checked
  · exact depthFiveMPDILEntry16_checked
  · exact depthFiveMPDILEntry17_checked
  · exact depthFiveMPDILEntry18_checked
  · exact depthFiveMPDILEntry19_checked
  · exact depthFiveMPDILEntry20_checked
  · exact depthFiveMPDILEntry21_checked
  · exact depthFiveMPDILEntry22_checked
  · exact depthFiveMPDILEntry23_checked
  · exact depthFiveMPDILEntry24_checked
  · exact depthFiveMPDILEntry25_checked
  · exact depthFiveMPDILEntry26_checked
  · exact depthFiveMPDILEntry27_checked
  · exact depthFiveMPDILEntry28_checked
  · exact depthFiveMPDILEntry29_checked
  · exact depthFiveMPDILEntry30_checked
  · exact depthFiveMPDILEntry31_checked
  · exact depthFiveMPDILEntry32_checked
  · exact depthFiveMPDILEntry33_checked
  · exact depthFiveMPDILEntry34_checked
  · exact depthFiveMPDILEntry35_checked
  · exact depthFiveMPDILEntry36_checked
  · exact depthFiveMPDILEntry37_checked
  · exact depthFiveMPDILEntry38_checked
  · exact depthFiveMPDILEntry39_checked
  · exact depthFiveMPDILEntry40_checked
  · exact depthFiveMPDILEntry41_checked
  · exact depthFiveMPDILEntry42_checked
  · exact depthFiveMPDILEntry43_checked
  · exact depthFiveMPDILEntry44_checked
  · exact depthFiveMPDILEntry45_checked
  · exact depthFiveMPDILEntry46_checked
  · exact depthFiveMPDILEntry47_checked
  · exact depthFiveMPDILEntry48_checked
  · exact depthFiveMPDILEntry49_checked
  · exact depthFiveMPDILEntry50_checked
  · exact depthFiveMPDILEntry51_checked

private theorem depthFiveMPDILCornerImage_eq (j : Fin 52) :
    depthFiveMPDILCornerImage j = cornerAdjustmentImages (depthFiveMPDILEntry j).shift := by
  fin_cases j
  · exact depthFiveMPDILCornerImage0_eq
  · exact depthFiveMPDILCornerImage1_eq
  · exact depthFiveMPDILCornerImage2_eq
  · exact depthFiveMPDILCornerImage3_eq
  · exact depthFiveMPDILCornerImage4_eq
  · exact depthFiveMPDILCornerImage5_eq
  · exact depthFiveMPDILCornerImage6_eq
  · exact depthFiveMPDILCornerImage7_eq
  · exact depthFiveMPDILCornerImage8_eq
  · exact depthFiveMPDILCornerImage9_eq
  · exact depthFiveMPDILCornerImage10_eq
  · exact depthFiveMPDILCornerImage11_eq
  · exact depthFiveMPDILCornerImage12_eq
  · exact depthFiveMPDILCornerImage13_eq
  · exact depthFiveMPDILCornerImage14_eq
  · exact depthFiveMPDILCornerImage15_eq
  · exact depthFiveMPDILCornerImage16_eq
  · exact depthFiveMPDILCornerImage17_eq
  · exact depthFiveMPDILCornerImage18_eq
  · exact depthFiveMPDILCornerImage19_eq
  · exact depthFiveMPDILCornerImage20_eq
  · exact depthFiveMPDILCornerImage21_eq
  · exact depthFiveMPDILCornerImage22_eq
  · exact depthFiveMPDILCornerImage23_eq
  · exact depthFiveMPDILCornerImage24_eq
  · exact depthFiveMPDILCornerImage25_eq
  · exact depthFiveMPDILCornerImage26_eq
  · exact depthFiveMPDILCornerImage27_eq
  · exact depthFiveMPDILCornerImage28_eq
  · exact depthFiveMPDILCornerImage29_eq
  · exact depthFiveMPDILCornerImage30_eq
  · exact depthFiveMPDILCornerImage31_eq
  · exact depthFiveMPDILCornerImage32_eq
  · exact depthFiveMPDILCornerImage33_eq
  · exact depthFiveMPDILCornerImage34_eq
  · exact depthFiveMPDILCornerImage35_eq
  · exact depthFiveMPDILCornerImage36_eq
  · exact depthFiveMPDILCornerImage37_eq
  · exact depthFiveMPDILCornerImage38_eq
  · exact depthFiveMPDILCornerImage39_eq
  · exact depthFiveMPDILCornerImage40_eq
  · exact depthFiveMPDILCornerImage41_eq
  · exact depthFiveMPDILCornerImage42_eq
  · exact depthFiveMPDILCornerImage43_eq
  · exact depthFiveMPDILCornerImage44_eq
  · exact depthFiveMPDILCornerImage45_eq
  · exact depthFiveMPDILCornerImage46_eq
  · exact depthFiveMPDILCornerImage47_eq
  · exact depthFiveMPDILCornerImage48_eq
  · exact depthFiveMPDILCornerImage49_eq
  · exact depthFiveMPDILCornerImage50_eq
  · exact depthFiveMPDILCornerImage51_eq

theorem depthFiveMPDILCornerImage_correct (j : Fin 52) (k : Fin 8) :
    (depthFiveMPDILCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveMPDILEntry j).shift) k := by
  rw [depthFiveMPDILCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
