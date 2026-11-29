module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart130
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart131
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart132
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart133
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart134
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart135
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart136
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart137
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart138
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart139
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle13 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock520, ahnhnaColumnBlock521, ahnhnaColumnBlock522, ahnhnaColumnBlock523,
  ahnhnaColumnBlock524, ahnhnaColumnBlock525, ahnhnaColumnBlock526, ahnhnaColumnBlock527,
  ahnhnaColumnBlock528, ahnhnaColumnBlock529, ahnhnaColumnBlock530, ahnhnaColumnBlock531,
  ahnhnaColumnBlock532, ahnhnaColumnBlock533, ahnhnaColumnBlock534, ahnhnaColumnBlock535,
  ahnhnaColumnBlock536, ahnhnaColumnBlock537, ahnhnaColumnBlock538, ahnhnaColumnBlock539,
  ahnhnaColumnBlock540, ahnhnaColumnBlock541, ahnhnaColumnBlock542, ahnhnaColumnBlock543,
  ahnhnaColumnBlock544, ahnhnaColumnBlock545, ahnhnaColumnBlock546, ahnhnaColumnBlock547,
  ahnhnaColumnBlock548, ahnhnaColumnBlock549, ahnhnaColumnBlock550, ahnhnaColumnBlock551,
  ahnhnaColumnBlock552, ahnhnaColumnBlock553, ahnhnaColumnBlock554, ahnhnaColumnBlock555,
  ahnhnaColumnBlock556, ahnhnaColumnBlock557, ahnhnaColumnBlock558, ahnhnaColumnBlock559
], rfl⟩

theorem ahnhnaColumnBundle13_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (520 + i.val)) (ahnhnaColumnBundle13.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock520_checked
  · exact ahnhnaColumnBlock521_checked
  · exact ahnhnaColumnBlock522_checked
  · exact ahnhnaColumnBlock523_checked
  · exact ahnhnaColumnBlock524_checked
  · exact ahnhnaColumnBlock525_checked
  · exact ahnhnaColumnBlock526_checked
  · exact ahnhnaColumnBlock527_checked
  · exact ahnhnaColumnBlock528_checked
  · exact ahnhnaColumnBlock529_checked
  · exact ahnhnaColumnBlock530_checked
  · exact ahnhnaColumnBlock531_checked
  · exact ahnhnaColumnBlock532_checked
  · exact ahnhnaColumnBlock533_checked
  · exact ahnhnaColumnBlock534_checked
  · exact ahnhnaColumnBlock535_checked
  · exact ahnhnaColumnBlock536_checked
  · exact ahnhnaColumnBlock537_checked
  · exact ahnhnaColumnBlock538_checked
  · exact ahnhnaColumnBlock539_checked
  · exact ahnhnaColumnBlock540_checked
  · exact ahnhnaColumnBlock541_checked
  · exact ahnhnaColumnBlock542_checked
  · exact ahnhnaColumnBlock543_checked
  · exact ahnhnaColumnBlock544_checked
  · exact ahnhnaColumnBlock545_checked
  · exact ahnhnaColumnBlock546_checked
  · exact ahnhnaColumnBlock547_checked
  · exact ahnhnaColumnBlock548_checked
  · exact ahnhnaColumnBlock549_checked
  · exact ahnhnaColumnBlock550_checked
  · exact ahnhnaColumnBlock551_checked
  · exact ahnhnaColumnBlock552_checked
  · exact ahnhnaColumnBlock553_checked
  · exact ahnhnaColumnBlock554_checked
  · exact ahnhnaColumnBlock555_checked
  · exact ahnhnaColumnBlock556_checked
  · exact ahnhnaColumnBlock557_checked
  · exact ahnhnaColumnBlock558_checked
  · exact ahnhnaColumnBlock559_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
