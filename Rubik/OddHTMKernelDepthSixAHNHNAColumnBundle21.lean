module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart210
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart211
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart212
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart213
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart214
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart215
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart216
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart217
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart218
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart219
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle21 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock840, ahnhnaColumnBlock841, ahnhnaColumnBlock842, ahnhnaColumnBlock843,
  ahnhnaColumnBlock844, ahnhnaColumnBlock845, ahnhnaColumnBlock846, ahnhnaColumnBlock847,
  ahnhnaColumnBlock848, ahnhnaColumnBlock849, ahnhnaColumnBlock850, ahnhnaColumnBlock851,
  ahnhnaColumnBlock852, ahnhnaColumnBlock853, ahnhnaColumnBlock854, ahnhnaColumnBlock855,
  ahnhnaColumnBlock856, ahnhnaColumnBlock857, ahnhnaColumnBlock858, ahnhnaColumnBlock859,
  ahnhnaColumnBlock860, ahnhnaColumnBlock861, ahnhnaColumnBlock862, ahnhnaColumnBlock863,
  ahnhnaColumnBlock864, ahnhnaColumnBlock865, ahnhnaColumnBlock866, ahnhnaColumnBlock867,
  ahnhnaColumnBlock868, ahnhnaColumnBlock869, ahnhnaColumnBlock870, ahnhnaColumnBlock871,
  ahnhnaColumnBlock872, ahnhnaColumnBlock873, ahnhnaColumnBlock874, ahnhnaColumnBlock875,
  ahnhnaColumnBlock876, ahnhnaColumnBlock877, ahnhnaColumnBlock878, ahnhnaColumnBlock879
], rfl⟩

theorem ahnhnaColumnBundle21_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (840 + i.val)) (ahnhnaColumnBundle21.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock840_checked
  · exact ahnhnaColumnBlock841_checked
  · exact ahnhnaColumnBlock842_checked
  · exact ahnhnaColumnBlock843_checked
  · exact ahnhnaColumnBlock844_checked
  · exact ahnhnaColumnBlock845_checked
  · exact ahnhnaColumnBlock846_checked
  · exact ahnhnaColumnBlock847_checked
  · exact ahnhnaColumnBlock848_checked
  · exact ahnhnaColumnBlock849_checked
  · exact ahnhnaColumnBlock850_checked
  · exact ahnhnaColumnBlock851_checked
  · exact ahnhnaColumnBlock852_checked
  · exact ahnhnaColumnBlock853_checked
  · exact ahnhnaColumnBlock854_checked
  · exact ahnhnaColumnBlock855_checked
  · exact ahnhnaColumnBlock856_checked
  · exact ahnhnaColumnBlock857_checked
  · exact ahnhnaColumnBlock858_checked
  · exact ahnhnaColumnBlock859_checked
  · exact ahnhnaColumnBlock860_checked
  · exact ahnhnaColumnBlock861_checked
  · exact ahnhnaColumnBlock862_checked
  · exact ahnhnaColumnBlock863_checked
  · exact ahnhnaColumnBlock864_checked
  · exact ahnhnaColumnBlock865_checked
  · exact ahnhnaColumnBlock866_checked
  · exact ahnhnaColumnBlock867_checked
  · exact ahnhnaColumnBlock868_checked
  · exact ahnhnaColumnBlock869_checked
  · exact ahnhnaColumnBlock870_checked
  · exact ahnhnaColumnBlock871_checked
  · exact ahnhnaColumnBlock872_checked
  · exact ahnhnaColumnBlock873_checked
  · exact ahnhnaColumnBlock874_checked
  · exact ahnhnaColumnBlock875_checked
  · exact ahnhnaColumnBlock876_checked
  · exact ahnhnaColumnBlock877_checked
  · exact ahnhnaColumnBlock878_checked
  · exact ahnhnaColumnBlock879_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
