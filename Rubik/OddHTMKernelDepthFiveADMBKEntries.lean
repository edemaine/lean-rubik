module

public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveADMBKEntryCheckPart5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMBKEntry_checked (j : Fin 30) : (depthFiveADMBKEntry j).check depthFiveADMBKBase = true := by
  fin_cases j
  · exact depthFiveADMBKEntry0_checked
  · exact depthFiveADMBKEntry1_checked
  · exact depthFiveADMBKEntry2_checked
  · exact depthFiveADMBKEntry3_checked
  · exact depthFiveADMBKEntry4_checked
  · exact depthFiveADMBKEntry5_checked
  · exact depthFiveADMBKEntry6_checked
  · exact depthFiveADMBKEntry7_checked
  · exact depthFiveADMBKEntry8_checked
  · exact depthFiveADMBKEntry9_checked
  · exact depthFiveADMBKEntry10_checked
  · exact depthFiveADMBKEntry11_checked
  · exact depthFiveADMBKEntry12_checked
  · exact depthFiveADMBKEntry13_checked
  · exact depthFiveADMBKEntry14_checked
  · exact depthFiveADMBKEntry15_checked
  · exact depthFiveADMBKEntry16_checked
  · exact depthFiveADMBKEntry17_checked
  · exact depthFiveADMBKEntry18_checked
  · exact depthFiveADMBKEntry19_checked
  · exact depthFiveADMBKEntry20_checked
  · exact depthFiveADMBKEntry21_checked
  · exact depthFiveADMBKEntry22_checked
  · exact depthFiveADMBKEntry23_checked
  · exact depthFiveADMBKEntry24_checked
  · exact depthFiveADMBKEntry25_checked
  · exact depthFiveADMBKEntry26_checked
  · exact depthFiveADMBKEntry27_checked
  · exact depthFiveADMBKEntry28_checked
  · exact depthFiveADMBKEntry29_checked

private theorem depthFiveADMBKCornerImage_eq (j : Fin 30) :
    depthFiveADMBKCornerImage j = cornerAdjustmentImages (depthFiveADMBKEntry j).shift := by
  fin_cases j
  · exact depthFiveADMBKCornerImage0_eq
  · exact depthFiveADMBKCornerImage1_eq
  · exact depthFiveADMBKCornerImage2_eq
  · exact depthFiveADMBKCornerImage3_eq
  · exact depthFiveADMBKCornerImage4_eq
  · exact depthFiveADMBKCornerImage5_eq
  · exact depthFiveADMBKCornerImage6_eq
  · exact depthFiveADMBKCornerImage7_eq
  · exact depthFiveADMBKCornerImage8_eq
  · exact depthFiveADMBKCornerImage9_eq
  · exact depthFiveADMBKCornerImage10_eq
  · exact depthFiveADMBKCornerImage11_eq
  · exact depthFiveADMBKCornerImage12_eq
  · exact depthFiveADMBKCornerImage13_eq
  · exact depthFiveADMBKCornerImage14_eq
  · exact depthFiveADMBKCornerImage15_eq
  · exact depthFiveADMBKCornerImage16_eq
  · exact depthFiveADMBKCornerImage17_eq
  · exact depthFiveADMBKCornerImage18_eq
  · exact depthFiveADMBKCornerImage19_eq
  · exact depthFiveADMBKCornerImage20_eq
  · exact depthFiveADMBKCornerImage21_eq
  · exact depthFiveADMBKCornerImage22_eq
  · exact depthFiveADMBKCornerImage23_eq
  · exact depthFiveADMBKCornerImage24_eq
  · exact depthFiveADMBKCornerImage25_eq
  · exact depthFiveADMBKCornerImage26_eq
  · exact depthFiveADMBKCornerImage27_eq
  · exact depthFiveADMBKCornerImage28_eq
  · exact depthFiveADMBKCornerImage29_eq

theorem depthFiveADMBKCornerImage_correct (j : Fin 30) (k : Fin 8) :
    (depthFiveADMBKCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveADMBKEntry j).shift) k := by
  rw [depthFiveADMBKCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
