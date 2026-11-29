module

public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveADMHPEntryCheckPart5
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveADMHPEntry_checked (j : Fin 27) : (depthFiveADMHPEntry j).check depthFiveADMHPBase = true := by
  fin_cases j
  · exact depthFiveADMHPEntry0_checked
  · exact depthFiveADMHPEntry1_checked
  · exact depthFiveADMHPEntry2_checked
  · exact depthFiveADMHPEntry3_checked
  · exact depthFiveADMHPEntry4_checked
  · exact depthFiveADMHPEntry5_checked
  · exact depthFiveADMHPEntry6_checked
  · exact depthFiveADMHPEntry7_checked
  · exact depthFiveADMHPEntry8_checked
  · exact depthFiveADMHPEntry9_checked
  · exact depthFiveADMHPEntry10_checked
  · exact depthFiveADMHPEntry11_checked
  · exact depthFiveADMHPEntry12_checked
  · exact depthFiveADMHPEntry13_checked
  · exact depthFiveADMHPEntry14_checked
  · exact depthFiveADMHPEntry15_checked
  · exact depthFiveADMHPEntry16_checked
  · exact depthFiveADMHPEntry17_checked
  · exact depthFiveADMHPEntry18_checked
  · exact depthFiveADMHPEntry19_checked
  · exact depthFiveADMHPEntry20_checked
  · exact depthFiveADMHPEntry21_checked
  · exact depthFiveADMHPEntry22_checked
  · exact depthFiveADMHPEntry23_checked
  · exact depthFiveADMHPEntry24_checked
  · exact depthFiveADMHPEntry25_checked
  · exact depthFiveADMHPEntry26_checked

private theorem depthFiveADMHPCornerImage_eq (j : Fin 27) :
    depthFiveADMHPCornerImage j = cornerAdjustmentImages (depthFiveADMHPEntry j).shift := by
  fin_cases j
  · exact depthFiveADMHPCornerImage0_eq
  · exact depthFiveADMHPCornerImage1_eq
  · exact depthFiveADMHPCornerImage2_eq
  · exact depthFiveADMHPCornerImage3_eq
  · exact depthFiveADMHPCornerImage4_eq
  · exact depthFiveADMHPCornerImage5_eq
  · exact depthFiveADMHPCornerImage6_eq
  · exact depthFiveADMHPCornerImage7_eq
  · exact depthFiveADMHPCornerImage8_eq
  · exact depthFiveADMHPCornerImage9_eq
  · exact depthFiveADMHPCornerImage10_eq
  · exact depthFiveADMHPCornerImage11_eq
  · exact depthFiveADMHPCornerImage12_eq
  · exact depthFiveADMHPCornerImage13_eq
  · exact depthFiveADMHPCornerImage14_eq
  · exact depthFiveADMHPCornerImage15_eq
  · exact depthFiveADMHPCornerImage16_eq
  · exact depthFiveADMHPCornerImage17_eq
  · exact depthFiveADMHPCornerImage18_eq
  · exact depthFiveADMHPCornerImage19_eq
  · exact depthFiveADMHPCornerImage20_eq
  · exact depthFiveADMHPCornerImage21_eq
  · exact depthFiveADMHPCornerImage22_eq
  · exact depthFiveADMHPCornerImage23_eq
  · exact depthFiveADMHPCornerImage24_eq
  · exact depthFiveADMHPCornerImage25_eq
  · exact depthFiveADMHPCornerImage26_eq

theorem depthFiveADMHPCornerImage_correct (j : Fin 27) (k : Fin 8) :
    (depthFiveADMHPCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveADMHPEntry j).shift) k := by
  rw [depthFiveADMHPCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
