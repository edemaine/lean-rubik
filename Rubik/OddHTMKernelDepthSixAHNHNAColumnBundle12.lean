module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart120
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart121
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart122
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart123
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart124
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart125
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart126
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart127
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart128
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart129
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle12 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock480, ahnhnaColumnBlock481, ahnhnaColumnBlock482, ahnhnaColumnBlock483,
  ahnhnaColumnBlock484, ahnhnaColumnBlock485, ahnhnaColumnBlock486, ahnhnaColumnBlock487,
  ahnhnaColumnBlock488, ahnhnaColumnBlock489, ahnhnaColumnBlock490, ahnhnaColumnBlock491,
  ahnhnaColumnBlock492, ahnhnaColumnBlock493, ahnhnaColumnBlock494, ahnhnaColumnBlock495,
  ahnhnaColumnBlock496, ahnhnaColumnBlock497, ahnhnaColumnBlock498, ahnhnaColumnBlock499,
  ahnhnaColumnBlock500, ahnhnaColumnBlock501, ahnhnaColumnBlock502, ahnhnaColumnBlock503,
  ahnhnaColumnBlock504, ahnhnaColumnBlock505, ahnhnaColumnBlock506, ahnhnaColumnBlock507,
  ahnhnaColumnBlock508, ahnhnaColumnBlock509, ahnhnaColumnBlock510, ahnhnaColumnBlock511,
  ahnhnaColumnBlock512, ahnhnaColumnBlock513, ahnhnaColumnBlock514, ahnhnaColumnBlock515,
  ahnhnaColumnBlock516, ahnhnaColumnBlock517, ahnhnaColumnBlock518, ahnhnaColumnBlock519
], rfl⟩

theorem ahnhnaColumnBundle12_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (480 + i.val)) (ahnhnaColumnBundle12.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock480_checked
  · exact ahnhnaColumnBlock481_checked
  · exact ahnhnaColumnBlock482_checked
  · exact ahnhnaColumnBlock483_checked
  · exact ahnhnaColumnBlock484_checked
  · exact ahnhnaColumnBlock485_checked
  · exact ahnhnaColumnBlock486_checked
  · exact ahnhnaColumnBlock487_checked
  · exact ahnhnaColumnBlock488_checked
  · exact ahnhnaColumnBlock489_checked
  · exact ahnhnaColumnBlock490_checked
  · exact ahnhnaColumnBlock491_checked
  · exact ahnhnaColumnBlock492_checked
  · exact ahnhnaColumnBlock493_checked
  · exact ahnhnaColumnBlock494_checked
  · exact ahnhnaColumnBlock495_checked
  · exact ahnhnaColumnBlock496_checked
  · exact ahnhnaColumnBlock497_checked
  · exact ahnhnaColumnBlock498_checked
  · exact ahnhnaColumnBlock499_checked
  · exact ahnhnaColumnBlock500_checked
  · exact ahnhnaColumnBlock501_checked
  · exact ahnhnaColumnBlock502_checked
  · exact ahnhnaColumnBlock503_checked
  · exact ahnhnaColumnBlock504_checked
  · exact ahnhnaColumnBlock505_checked
  · exact ahnhnaColumnBlock506_checked
  · exact ahnhnaColumnBlock507_checked
  · exact ahnhnaColumnBlock508_checked
  · exact ahnhnaColumnBlock509_checked
  · exact ahnhnaColumnBlock510_checked
  · exact ahnhnaColumnBlock511_checked
  · exact ahnhnaColumnBlock512_checked
  · exact ahnhnaColumnBlock513_checked
  · exact ahnhnaColumnBlock514_checked
  · exact ahnhnaColumnBlock515_checked
  · exact ahnhnaColumnBlock516_checked
  · exact ahnhnaColumnBlock517_checked
  · exact ahnhnaColumnBlock518_checked
  · exact ahnhnaColumnBlock519_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
