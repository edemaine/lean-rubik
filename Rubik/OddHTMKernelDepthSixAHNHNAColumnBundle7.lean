module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart70
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart71
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart72
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart73
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart74
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart75
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart76
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart77
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart78
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart79
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle7 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock280, ahnhnaColumnBlock281, ahnhnaColumnBlock282, ahnhnaColumnBlock283,
  ahnhnaColumnBlock284, ahnhnaColumnBlock285, ahnhnaColumnBlock286, ahnhnaColumnBlock287,
  ahnhnaColumnBlock288, ahnhnaColumnBlock289, ahnhnaColumnBlock290, ahnhnaColumnBlock291,
  ahnhnaColumnBlock292, ahnhnaColumnBlock293, ahnhnaColumnBlock294, ahnhnaColumnBlock295,
  ahnhnaColumnBlock296, ahnhnaColumnBlock297, ahnhnaColumnBlock298, ahnhnaColumnBlock299,
  ahnhnaColumnBlock300, ahnhnaColumnBlock301, ahnhnaColumnBlock302, ahnhnaColumnBlock303,
  ahnhnaColumnBlock304, ahnhnaColumnBlock305, ahnhnaColumnBlock306, ahnhnaColumnBlock307,
  ahnhnaColumnBlock308, ahnhnaColumnBlock309, ahnhnaColumnBlock310, ahnhnaColumnBlock311,
  ahnhnaColumnBlock312, ahnhnaColumnBlock313, ahnhnaColumnBlock314, ahnhnaColumnBlock315,
  ahnhnaColumnBlock316, ahnhnaColumnBlock317, ahnhnaColumnBlock318, ahnhnaColumnBlock319
], rfl⟩

theorem ahnhnaColumnBundle7_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (280 + i.val)) (ahnhnaColumnBundle7.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock280_checked
  · exact ahnhnaColumnBlock281_checked
  · exact ahnhnaColumnBlock282_checked
  · exact ahnhnaColumnBlock283_checked
  · exact ahnhnaColumnBlock284_checked
  · exact ahnhnaColumnBlock285_checked
  · exact ahnhnaColumnBlock286_checked
  · exact ahnhnaColumnBlock287_checked
  · exact ahnhnaColumnBlock288_checked
  · exact ahnhnaColumnBlock289_checked
  · exact ahnhnaColumnBlock290_checked
  · exact ahnhnaColumnBlock291_checked
  · exact ahnhnaColumnBlock292_checked
  · exact ahnhnaColumnBlock293_checked
  · exact ahnhnaColumnBlock294_checked
  · exact ahnhnaColumnBlock295_checked
  · exact ahnhnaColumnBlock296_checked
  · exact ahnhnaColumnBlock297_checked
  · exact ahnhnaColumnBlock298_checked
  · exact ahnhnaColumnBlock299_checked
  · exact ahnhnaColumnBlock300_checked
  · exact ahnhnaColumnBlock301_checked
  · exact ahnhnaColumnBlock302_checked
  · exact ahnhnaColumnBlock303_checked
  · exact ahnhnaColumnBlock304_checked
  · exact ahnhnaColumnBlock305_checked
  · exact ahnhnaColumnBlock306_checked
  · exact ahnhnaColumnBlock307_checked
  · exact ahnhnaColumnBlock308_checked
  · exact ahnhnaColumnBlock309_checked
  · exact ahnhnaColumnBlock310_checked
  · exact ahnhnaColumnBlock311_checked
  · exact ahnhnaColumnBlock312_checked
  · exact ahnhnaColumnBlock313_checked
  · exact ahnhnaColumnBlock314_checked
  · exact ahnhnaColumnBlock315_checked
  · exact ahnhnaColumnBlock316_checked
  · exact ahnhnaColumnBlock317_checked
  · exact ahnhnaColumnBlock318_checked
  · exact ahnhnaColumnBlock319_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
