module

public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart0
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart1
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart2
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart3
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart4
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart5
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart6
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart7
public import Rubik.OddHTMKernelDepthFiveMHBNGEntryCheckPart8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem depthFiveMHBNGEntry_checked (j : Fin 42) : (depthFiveMHBNGEntry j).check depthFiveMHBNGBase = true := by
  fin_cases j
  · exact depthFiveMHBNGEntry0_checked
  · exact depthFiveMHBNGEntry1_checked
  · exact depthFiveMHBNGEntry2_checked
  · exact depthFiveMHBNGEntry3_checked
  · exact depthFiveMHBNGEntry4_checked
  · exact depthFiveMHBNGEntry5_checked
  · exact depthFiveMHBNGEntry6_checked
  · exact depthFiveMHBNGEntry7_checked
  · exact depthFiveMHBNGEntry8_checked
  · exact depthFiveMHBNGEntry9_checked
  · exact depthFiveMHBNGEntry10_checked
  · exact depthFiveMHBNGEntry11_checked
  · exact depthFiveMHBNGEntry12_checked
  · exact depthFiveMHBNGEntry13_checked
  · exact depthFiveMHBNGEntry14_checked
  · exact depthFiveMHBNGEntry15_checked
  · exact depthFiveMHBNGEntry16_checked
  · exact depthFiveMHBNGEntry17_checked
  · exact depthFiveMHBNGEntry18_checked
  · exact depthFiveMHBNGEntry19_checked
  · exact depthFiveMHBNGEntry20_checked
  · exact depthFiveMHBNGEntry21_checked
  · exact depthFiveMHBNGEntry22_checked
  · exact depthFiveMHBNGEntry23_checked
  · exact depthFiveMHBNGEntry24_checked
  · exact depthFiveMHBNGEntry25_checked
  · exact depthFiveMHBNGEntry26_checked
  · exact depthFiveMHBNGEntry27_checked
  · exact depthFiveMHBNGEntry28_checked
  · exact depthFiveMHBNGEntry29_checked
  · exact depthFiveMHBNGEntry30_checked
  · exact depthFiveMHBNGEntry31_checked
  · exact depthFiveMHBNGEntry32_checked
  · exact depthFiveMHBNGEntry33_checked
  · exact depthFiveMHBNGEntry34_checked
  · exact depthFiveMHBNGEntry35_checked
  · exact depthFiveMHBNGEntry36_checked
  · exact depthFiveMHBNGEntry37_checked
  · exact depthFiveMHBNGEntry38_checked
  · exact depthFiveMHBNGEntry39_checked
  · exact depthFiveMHBNGEntry40_checked
  · exact depthFiveMHBNGEntry41_checked

private theorem depthFiveMHBNGCornerImage_eq (j : Fin 42) :
    depthFiveMHBNGCornerImage j = cornerAdjustmentImages (depthFiveMHBNGEntry j).shift := by
  fin_cases j
  · exact depthFiveMHBNGCornerImage0_eq
  · exact depthFiveMHBNGCornerImage1_eq
  · exact depthFiveMHBNGCornerImage2_eq
  · exact depthFiveMHBNGCornerImage3_eq
  · exact depthFiveMHBNGCornerImage4_eq
  · exact depthFiveMHBNGCornerImage5_eq
  · exact depthFiveMHBNGCornerImage6_eq
  · exact depthFiveMHBNGCornerImage7_eq
  · exact depthFiveMHBNGCornerImage8_eq
  · exact depthFiveMHBNGCornerImage9_eq
  · exact depthFiveMHBNGCornerImage10_eq
  · exact depthFiveMHBNGCornerImage11_eq
  · exact depthFiveMHBNGCornerImage12_eq
  · exact depthFiveMHBNGCornerImage13_eq
  · exact depthFiveMHBNGCornerImage14_eq
  · exact depthFiveMHBNGCornerImage15_eq
  · exact depthFiveMHBNGCornerImage16_eq
  · exact depthFiveMHBNGCornerImage17_eq
  · exact depthFiveMHBNGCornerImage18_eq
  · exact depthFiveMHBNGCornerImage19_eq
  · exact depthFiveMHBNGCornerImage20_eq
  · exact depthFiveMHBNGCornerImage21_eq
  · exact depthFiveMHBNGCornerImage22_eq
  · exact depthFiveMHBNGCornerImage23_eq
  · exact depthFiveMHBNGCornerImage24_eq
  · exact depthFiveMHBNGCornerImage25_eq
  · exact depthFiveMHBNGCornerImage26_eq
  · exact depthFiveMHBNGCornerImage27_eq
  · exact depthFiveMHBNGCornerImage28_eq
  · exact depthFiveMHBNGCornerImage29_eq
  · exact depthFiveMHBNGCornerImage30_eq
  · exact depthFiveMHBNGCornerImage31_eq
  · exact depthFiveMHBNGCornerImage32_eq
  · exact depthFiveMHBNGCornerImage33_eq
  · exact depthFiveMHBNGCornerImage34_eq
  · exact depthFiveMHBNGCornerImage35_eq
  · exact depthFiveMHBNGCornerImage36_eq
  · exact depthFiveMHBNGCornerImage37_eq
  · exact depthFiveMHBNGCornerImage38_eq
  · exact depthFiveMHBNGCornerImage39_eq
  · exact depthFiveMHBNGCornerImage40_eq
  · exact depthFiveMHBNGCornerImage41_eq

theorem depthFiveMHBNGCornerImage_correct (j : Fin 42) (k : Fin 8) :
    (depthFiveMHBNGCornerImage j)[k.val] = corners (routedPhaseWord (depthFiveMHBNGEntry j).shift) k := by
  rw [depthFiveMHBNGCornerImage_eq]
  exact cornerAdjustmentImages_spec _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
