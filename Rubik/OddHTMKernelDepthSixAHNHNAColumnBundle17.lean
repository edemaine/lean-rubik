module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart170
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart171
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart172
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart173
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart174
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart175
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart176
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart177
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart178
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart179
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle17 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock680, ahnhnaColumnBlock681, ahnhnaColumnBlock682, ahnhnaColumnBlock683,
  ahnhnaColumnBlock684, ahnhnaColumnBlock685, ahnhnaColumnBlock686, ahnhnaColumnBlock687,
  ahnhnaColumnBlock688, ahnhnaColumnBlock689, ahnhnaColumnBlock690, ahnhnaColumnBlock691,
  ahnhnaColumnBlock692, ahnhnaColumnBlock693, ahnhnaColumnBlock694, ahnhnaColumnBlock695,
  ahnhnaColumnBlock696, ahnhnaColumnBlock697, ahnhnaColumnBlock698, ahnhnaColumnBlock699,
  ahnhnaColumnBlock700, ahnhnaColumnBlock701, ahnhnaColumnBlock702, ahnhnaColumnBlock703,
  ahnhnaColumnBlock704, ahnhnaColumnBlock705, ahnhnaColumnBlock706, ahnhnaColumnBlock707,
  ahnhnaColumnBlock708, ahnhnaColumnBlock709, ahnhnaColumnBlock710, ahnhnaColumnBlock711,
  ahnhnaColumnBlock712, ahnhnaColumnBlock713, ahnhnaColumnBlock714, ahnhnaColumnBlock715,
  ahnhnaColumnBlock716, ahnhnaColumnBlock717, ahnhnaColumnBlock718, ahnhnaColumnBlock719
], rfl⟩

theorem ahnhnaColumnBundle17_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (680 + i.val)) (ahnhnaColumnBundle17.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock680_checked
  · exact ahnhnaColumnBlock681_checked
  · exact ahnhnaColumnBlock682_checked
  · exact ahnhnaColumnBlock683_checked
  · exact ahnhnaColumnBlock684_checked
  · exact ahnhnaColumnBlock685_checked
  · exact ahnhnaColumnBlock686_checked
  · exact ahnhnaColumnBlock687_checked
  · exact ahnhnaColumnBlock688_checked
  · exact ahnhnaColumnBlock689_checked
  · exact ahnhnaColumnBlock690_checked
  · exact ahnhnaColumnBlock691_checked
  · exact ahnhnaColumnBlock692_checked
  · exact ahnhnaColumnBlock693_checked
  · exact ahnhnaColumnBlock694_checked
  · exact ahnhnaColumnBlock695_checked
  · exact ahnhnaColumnBlock696_checked
  · exact ahnhnaColumnBlock697_checked
  · exact ahnhnaColumnBlock698_checked
  · exact ahnhnaColumnBlock699_checked
  · exact ahnhnaColumnBlock700_checked
  · exact ahnhnaColumnBlock701_checked
  · exact ahnhnaColumnBlock702_checked
  · exact ahnhnaColumnBlock703_checked
  · exact ahnhnaColumnBlock704_checked
  · exact ahnhnaColumnBlock705_checked
  · exact ahnhnaColumnBlock706_checked
  · exact ahnhnaColumnBlock707_checked
  · exact ahnhnaColumnBlock708_checked
  · exact ahnhnaColumnBlock709_checked
  · exact ahnhnaColumnBlock710_checked
  · exact ahnhnaColumnBlock711_checked
  · exact ahnhnaColumnBlock712_checked
  · exact ahnhnaColumnBlock713_checked
  · exact ahnhnaColumnBlock714_checked
  · exact ahnhnaColumnBlock715_checked
  · exact ahnhnaColumnBlock716_checked
  · exact ahnhnaColumnBlock717_checked
  · exact ahnhnaColumnBlock718_checked
  · exact ahnhnaColumnBlock719_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
