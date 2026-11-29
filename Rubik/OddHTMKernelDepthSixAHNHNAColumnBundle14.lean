module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart140
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart141
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart142
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart143
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart144
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart145
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart146
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart147
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart148
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart149
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle14 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock560, ahnhnaColumnBlock561, ahnhnaColumnBlock562, ahnhnaColumnBlock563,
  ahnhnaColumnBlock564, ahnhnaColumnBlock565, ahnhnaColumnBlock566, ahnhnaColumnBlock567,
  ahnhnaColumnBlock568, ahnhnaColumnBlock569, ahnhnaColumnBlock570, ahnhnaColumnBlock571,
  ahnhnaColumnBlock572, ahnhnaColumnBlock573, ahnhnaColumnBlock574, ahnhnaColumnBlock575,
  ahnhnaColumnBlock576, ahnhnaColumnBlock577, ahnhnaColumnBlock578, ahnhnaColumnBlock579,
  ahnhnaColumnBlock580, ahnhnaColumnBlock581, ahnhnaColumnBlock582, ahnhnaColumnBlock583,
  ahnhnaColumnBlock584, ahnhnaColumnBlock585, ahnhnaColumnBlock586, ahnhnaColumnBlock587,
  ahnhnaColumnBlock588, ahnhnaColumnBlock589, ahnhnaColumnBlock590, ahnhnaColumnBlock591,
  ahnhnaColumnBlock592, ahnhnaColumnBlock593, ahnhnaColumnBlock594, ahnhnaColumnBlock595,
  ahnhnaColumnBlock596, ahnhnaColumnBlock597, ahnhnaColumnBlock598, ahnhnaColumnBlock599
], rfl⟩

theorem ahnhnaColumnBundle14_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (560 + i.val)) (ahnhnaColumnBundle14.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock560_checked
  · exact ahnhnaColumnBlock561_checked
  · exact ahnhnaColumnBlock562_checked
  · exact ahnhnaColumnBlock563_checked
  · exact ahnhnaColumnBlock564_checked
  · exact ahnhnaColumnBlock565_checked
  · exact ahnhnaColumnBlock566_checked
  · exact ahnhnaColumnBlock567_checked
  · exact ahnhnaColumnBlock568_checked
  · exact ahnhnaColumnBlock569_checked
  · exact ahnhnaColumnBlock570_checked
  · exact ahnhnaColumnBlock571_checked
  · exact ahnhnaColumnBlock572_checked
  · exact ahnhnaColumnBlock573_checked
  · exact ahnhnaColumnBlock574_checked
  · exact ahnhnaColumnBlock575_checked
  · exact ahnhnaColumnBlock576_checked
  · exact ahnhnaColumnBlock577_checked
  · exact ahnhnaColumnBlock578_checked
  · exact ahnhnaColumnBlock579_checked
  · exact ahnhnaColumnBlock580_checked
  · exact ahnhnaColumnBlock581_checked
  · exact ahnhnaColumnBlock582_checked
  · exact ahnhnaColumnBlock583_checked
  · exact ahnhnaColumnBlock584_checked
  · exact ahnhnaColumnBlock585_checked
  · exact ahnhnaColumnBlock586_checked
  · exact ahnhnaColumnBlock587_checked
  · exact ahnhnaColumnBlock588_checked
  · exact ahnhnaColumnBlock589_checked
  · exact ahnhnaColumnBlock590_checked
  · exact ahnhnaColumnBlock591_checked
  · exact ahnhnaColumnBlock592_checked
  · exact ahnhnaColumnBlock593_checked
  · exact ahnhnaColumnBlock594_checked
  · exact ahnhnaColumnBlock595_checked
  · exact ahnhnaColumnBlock596_checked
  · exact ahnhnaColumnBlock597_checked
  · exact ahnhnaColumnBlock598_checked
  · exact ahnhnaColumnBlock599_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
