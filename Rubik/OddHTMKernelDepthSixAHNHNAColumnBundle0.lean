module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart0
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart1
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart2
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart3
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart4
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart5
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart6
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart7
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart8
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart9
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle0 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock0, ahnhnaColumnBlock1, ahnhnaColumnBlock2, ahnhnaColumnBlock3,
  ahnhnaColumnBlock4, ahnhnaColumnBlock5, ahnhnaColumnBlock6, ahnhnaColumnBlock7,
  ahnhnaColumnBlock8, ahnhnaColumnBlock9, ahnhnaColumnBlock10, ahnhnaColumnBlock11,
  ahnhnaColumnBlock12, ahnhnaColumnBlock13, ahnhnaColumnBlock14, ahnhnaColumnBlock15,
  ahnhnaColumnBlock16, ahnhnaColumnBlock17, ahnhnaColumnBlock18, ahnhnaColumnBlock19,
  ahnhnaColumnBlock20, ahnhnaColumnBlock21, ahnhnaColumnBlock22, ahnhnaColumnBlock23,
  ahnhnaColumnBlock24, ahnhnaColumnBlock25, ahnhnaColumnBlock26, ahnhnaColumnBlock27,
  ahnhnaColumnBlock28, ahnhnaColumnBlock29, ahnhnaColumnBlock30, ahnhnaColumnBlock31,
  ahnhnaColumnBlock32, ahnhnaColumnBlock33, ahnhnaColumnBlock34, ahnhnaColumnBlock35,
  ahnhnaColumnBlock36, ahnhnaColumnBlock37, ahnhnaColumnBlock38, ahnhnaColumnBlock39
], rfl⟩

theorem ahnhnaColumnBundle0_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (0 + i.val)) (ahnhnaColumnBundle0.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock0_checked
  · exact ahnhnaColumnBlock1_checked
  · exact ahnhnaColumnBlock2_checked
  · exact ahnhnaColumnBlock3_checked
  · exact ahnhnaColumnBlock4_checked
  · exact ahnhnaColumnBlock5_checked
  · exact ahnhnaColumnBlock6_checked
  · exact ahnhnaColumnBlock7_checked
  · exact ahnhnaColumnBlock8_checked
  · exact ahnhnaColumnBlock9_checked
  · exact ahnhnaColumnBlock10_checked
  · exact ahnhnaColumnBlock11_checked
  · exact ahnhnaColumnBlock12_checked
  · exact ahnhnaColumnBlock13_checked
  · exact ahnhnaColumnBlock14_checked
  · exact ahnhnaColumnBlock15_checked
  · exact ahnhnaColumnBlock16_checked
  · exact ahnhnaColumnBlock17_checked
  · exact ahnhnaColumnBlock18_checked
  · exact ahnhnaColumnBlock19_checked
  · exact ahnhnaColumnBlock20_checked
  · exact ahnhnaColumnBlock21_checked
  · exact ahnhnaColumnBlock22_checked
  · exact ahnhnaColumnBlock23_checked
  · exact ahnhnaColumnBlock24_checked
  · exact ahnhnaColumnBlock25_checked
  · exact ahnhnaColumnBlock26_checked
  · exact ahnhnaColumnBlock27_checked
  · exact ahnhnaColumnBlock28_checked
  · exact ahnhnaColumnBlock29_checked
  · exact ahnhnaColumnBlock30_checked
  · exact ahnhnaColumnBlock31_checked
  · exact ahnhnaColumnBlock32_checked
  · exact ahnhnaColumnBlock33_checked
  · exact ahnhnaColumnBlock34_checked
  · exact ahnhnaColumnBlock35_checked
  · exact ahnhnaColumnBlock36_checked
  · exact ahnhnaColumnBlock37_checked
  · exact ahnhnaColumnBlock38_checked
  · exact ahnhnaColumnBlock39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
