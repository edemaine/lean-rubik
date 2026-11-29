module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart150
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart151
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart152
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart153
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart154
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart155
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart156
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart157
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart158
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart159
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle15 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock600, ahnhnaColumnBlock601, ahnhnaColumnBlock602, ahnhnaColumnBlock603,
  ahnhnaColumnBlock604, ahnhnaColumnBlock605, ahnhnaColumnBlock606, ahnhnaColumnBlock607,
  ahnhnaColumnBlock608, ahnhnaColumnBlock609, ahnhnaColumnBlock610, ahnhnaColumnBlock611,
  ahnhnaColumnBlock612, ahnhnaColumnBlock613, ahnhnaColumnBlock614, ahnhnaColumnBlock615,
  ahnhnaColumnBlock616, ahnhnaColumnBlock617, ahnhnaColumnBlock618, ahnhnaColumnBlock619,
  ahnhnaColumnBlock620, ahnhnaColumnBlock621, ahnhnaColumnBlock622, ahnhnaColumnBlock623,
  ahnhnaColumnBlock624, ahnhnaColumnBlock625, ahnhnaColumnBlock626, ahnhnaColumnBlock627,
  ahnhnaColumnBlock628, ahnhnaColumnBlock629, ahnhnaColumnBlock630, ahnhnaColumnBlock631,
  ahnhnaColumnBlock632, ahnhnaColumnBlock633, ahnhnaColumnBlock634, ahnhnaColumnBlock635,
  ahnhnaColumnBlock636, ahnhnaColumnBlock637, ahnhnaColumnBlock638, ahnhnaColumnBlock639
], rfl⟩

theorem ahnhnaColumnBundle15_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (600 + i.val)) (ahnhnaColumnBundle15.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock600_checked
  · exact ahnhnaColumnBlock601_checked
  · exact ahnhnaColumnBlock602_checked
  · exact ahnhnaColumnBlock603_checked
  · exact ahnhnaColumnBlock604_checked
  · exact ahnhnaColumnBlock605_checked
  · exact ahnhnaColumnBlock606_checked
  · exact ahnhnaColumnBlock607_checked
  · exact ahnhnaColumnBlock608_checked
  · exact ahnhnaColumnBlock609_checked
  · exact ahnhnaColumnBlock610_checked
  · exact ahnhnaColumnBlock611_checked
  · exact ahnhnaColumnBlock612_checked
  · exact ahnhnaColumnBlock613_checked
  · exact ahnhnaColumnBlock614_checked
  · exact ahnhnaColumnBlock615_checked
  · exact ahnhnaColumnBlock616_checked
  · exact ahnhnaColumnBlock617_checked
  · exact ahnhnaColumnBlock618_checked
  · exact ahnhnaColumnBlock619_checked
  · exact ahnhnaColumnBlock620_checked
  · exact ahnhnaColumnBlock621_checked
  · exact ahnhnaColumnBlock622_checked
  · exact ahnhnaColumnBlock623_checked
  · exact ahnhnaColumnBlock624_checked
  · exact ahnhnaColumnBlock625_checked
  · exact ahnhnaColumnBlock626_checked
  · exact ahnhnaColumnBlock627_checked
  · exact ahnhnaColumnBlock628_checked
  · exact ahnhnaColumnBlock629_checked
  · exact ahnhnaColumnBlock630_checked
  · exact ahnhnaColumnBlock631_checked
  · exact ahnhnaColumnBlock632_checked
  · exact ahnhnaColumnBlock633_checked
  · exact ahnhnaColumnBlock634_checked
  · exact ahnhnaColumnBlock635_checked
  · exact ahnhnaColumnBlock636_checked
  · exact ahnhnaColumnBlock637_checked
  · exact ahnhnaColumnBlock638_checked
  · exact ahnhnaColumnBlock639_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
