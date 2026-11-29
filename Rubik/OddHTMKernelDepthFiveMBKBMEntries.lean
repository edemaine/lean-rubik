module

public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart5
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart6
public import Rubik.OddHTMKernelDepthFiveMBKBMEntryCheckPart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMBKBMEntry_checked (j : Fin 36) : (depthFiveMBKBMEntry j).check depthFiveMBKBMBase = true := by
  fin_cases j
  · exact depthFiveMBKBMEntry0_checked
  · exact depthFiveMBKBMEntry1_checked
  · exact depthFiveMBKBMEntry2_checked
  · exact depthFiveMBKBMEntry3_checked
  · exact depthFiveMBKBMEntry4_checked
  · exact depthFiveMBKBMEntry5_checked
  · exact depthFiveMBKBMEntry6_checked
  · exact depthFiveMBKBMEntry7_checked
  · exact depthFiveMBKBMEntry8_checked
  · exact depthFiveMBKBMEntry9_checked
  · exact depthFiveMBKBMEntry10_checked
  · exact depthFiveMBKBMEntry11_checked
  · exact depthFiveMBKBMEntry12_checked
  · exact depthFiveMBKBMEntry13_checked
  · exact depthFiveMBKBMEntry14_checked
  · exact depthFiveMBKBMEntry15_checked
  · exact depthFiveMBKBMEntry16_checked
  · exact depthFiveMBKBMEntry17_checked
  · exact depthFiveMBKBMEntry18_checked
  · exact depthFiveMBKBMEntry19_checked
  · exact depthFiveMBKBMEntry20_checked
  · exact depthFiveMBKBMEntry21_checked
  · exact depthFiveMBKBMEntry22_checked
  · exact depthFiveMBKBMEntry23_checked
  · exact depthFiveMBKBMEntry24_checked
  · exact depthFiveMBKBMEntry25_checked
  · exact depthFiveMBKBMEntry26_checked
  · exact depthFiveMBKBMEntry27_checked
  · exact depthFiveMBKBMEntry28_checked
  · exact depthFiveMBKBMEntry29_checked
  · exact depthFiveMBKBMEntry30_checked
  · exact depthFiveMBKBMEntry31_checked
  · exact depthFiveMBKBMEntry32_checked
  · exact depthFiveMBKBMEntry33_checked
  · exact depthFiveMBKBMEntry34_checked
  · exact depthFiveMBKBMEntry35_checked

private theorem depthFiveMBKBMCornerImage_eq (j : Fin 36) :
    depthFiveMBKBMCornerImage j = cornerAdjustmentImages (depthFiveMBKBMEntry j).shift := by
  fin_cases j
  · exact depthFiveMBKBMCornerImage0_eq
  · exact depthFiveMBKBMCornerImage1_eq
  · exact depthFiveMBKBMCornerImage2_eq
  · exact depthFiveMBKBMCornerImage3_eq
  · exact depthFiveMBKBMCornerImage4_eq
  · exact depthFiveMBKBMCornerImage5_eq
  · exact depthFiveMBKBMCornerImage6_eq
  · exact depthFiveMBKBMCornerImage7_eq
  · exact depthFiveMBKBMCornerImage8_eq
  · exact depthFiveMBKBMCornerImage9_eq
  · exact depthFiveMBKBMCornerImage10_eq
  · exact depthFiveMBKBMCornerImage11_eq
  · exact depthFiveMBKBMCornerImage12_eq
  · exact depthFiveMBKBMCornerImage13_eq
  · exact depthFiveMBKBMCornerImage14_eq
  · exact depthFiveMBKBMCornerImage15_eq
  · exact depthFiveMBKBMCornerImage16_eq
  · exact depthFiveMBKBMCornerImage17_eq
  · exact depthFiveMBKBMCornerImage18_eq
  · exact depthFiveMBKBMCornerImage19_eq
  · exact depthFiveMBKBMCornerImage20_eq
  · exact depthFiveMBKBMCornerImage21_eq
  · exact depthFiveMBKBMCornerImage22_eq
  · exact depthFiveMBKBMCornerImage23_eq
  · exact depthFiveMBKBMCornerImage24_eq
  · exact depthFiveMBKBMCornerImage25_eq
  · exact depthFiveMBKBMCornerImage26_eq
  · exact depthFiveMBKBMCornerImage27_eq
  · exact depthFiveMBKBMCornerImage28_eq
  · exact depthFiveMBKBMCornerImage29_eq
  · exact depthFiveMBKBMCornerImage30_eq
  · exact depthFiveMBKBMCornerImage31_eq
  · exact depthFiveMBKBMCornerImage32_eq
  · exact depthFiveMBKBMCornerImage33_eq
  · exact depthFiveMBKBMCornerImage34_eq
  · exact depthFiveMBKBMCornerImage35_eq

theorem depthFiveMBKBMCornerImage_correct (j : Fin 36) (k : Fin 8) :
    (depthFiveMBKBMCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveMBKBMEntry j).shift) k := by
  rw [depthFiveMBKBMCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
