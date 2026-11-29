module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart180
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart181
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart182
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart183
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart184
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart185
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart186
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart187
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart188
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart189
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle18 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock720, ahnhnaColumnBlock721, ahnhnaColumnBlock722, ahnhnaColumnBlock723,
  ahnhnaColumnBlock724, ahnhnaColumnBlock725, ahnhnaColumnBlock726, ahnhnaColumnBlock727,
  ahnhnaColumnBlock728, ahnhnaColumnBlock729, ahnhnaColumnBlock730, ahnhnaColumnBlock731,
  ahnhnaColumnBlock732, ahnhnaColumnBlock733, ahnhnaColumnBlock734, ahnhnaColumnBlock735,
  ahnhnaColumnBlock736, ahnhnaColumnBlock737, ahnhnaColumnBlock738, ahnhnaColumnBlock739,
  ahnhnaColumnBlock740, ahnhnaColumnBlock741, ahnhnaColumnBlock742, ahnhnaColumnBlock743,
  ahnhnaColumnBlock744, ahnhnaColumnBlock745, ahnhnaColumnBlock746, ahnhnaColumnBlock747,
  ahnhnaColumnBlock748, ahnhnaColumnBlock749, ahnhnaColumnBlock750, ahnhnaColumnBlock751,
  ahnhnaColumnBlock752, ahnhnaColumnBlock753, ahnhnaColumnBlock754, ahnhnaColumnBlock755,
  ahnhnaColumnBlock756, ahnhnaColumnBlock757, ahnhnaColumnBlock758, ahnhnaColumnBlock759
], rfl⟩

theorem ahnhnaColumnBundle18_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (720 + i.val)) (ahnhnaColumnBundle18.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock720_checked
  · exact ahnhnaColumnBlock721_checked
  · exact ahnhnaColumnBlock722_checked
  · exact ahnhnaColumnBlock723_checked
  · exact ahnhnaColumnBlock724_checked
  · exact ahnhnaColumnBlock725_checked
  · exact ahnhnaColumnBlock726_checked
  · exact ahnhnaColumnBlock727_checked
  · exact ahnhnaColumnBlock728_checked
  · exact ahnhnaColumnBlock729_checked
  · exact ahnhnaColumnBlock730_checked
  · exact ahnhnaColumnBlock731_checked
  · exact ahnhnaColumnBlock732_checked
  · exact ahnhnaColumnBlock733_checked
  · exact ahnhnaColumnBlock734_checked
  · exact ahnhnaColumnBlock735_checked
  · exact ahnhnaColumnBlock736_checked
  · exact ahnhnaColumnBlock737_checked
  · exact ahnhnaColumnBlock738_checked
  · exact ahnhnaColumnBlock739_checked
  · exact ahnhnaColumnBlock740_checked
  · exact ahnhnaColumnBlock741_checked
  · exact ahnhnaColumnBlock742_checked
  · exact ahnhnaColumnBlock743_checked
  · exact ahnhnaColumnBlock744_checked
  · exact ahnhnaColumnBlock745_checked
  · exact ahnhnaColumnBlock746_checked
  · exact ahnhnaColumnBlock747_checked
  · exact ahnhnaColumnBlock748_checked
  · exact ahnhnaColumnBlock749_checked
  · exact ahnhnaColumnBlock750_checked
  · exact ahnhnaColumnBlock751_checked
  · exact ahnhnaColumnBlock752_checked
  · exact ahnhnaColumnBlock753_checked
  · exact ahnhnaColumnBlock754_checked
  · exact ahnhnaColumnBlock755_checked
  · exact ahnhnaColumnBlock756_checked
  · exact ahnhnaColumnBlock757_checked
  · exact ahnhnaColumnBlock758_checked
  · exact ahnhnaColumnBlock759_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
