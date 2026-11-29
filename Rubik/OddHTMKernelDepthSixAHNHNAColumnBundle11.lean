module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart110
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart111
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart112
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart113
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart114
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart115
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart116
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart117
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart118
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart119
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle11 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock440, ahnhnaColumnBlock441, ahnhnaColumnBlock442, ahnhnaColumnBlock443,
  ahnhnaColumnBlock444, ahnhnaColumnBlock445, ahnhnaColumnBlock446, ahnhnaColumnBlock447,
  ahnhnaColumnBlock448, ahnhnaColumnBlock449, ahnhnaColumnBlock450, ahnhnaColumnBlock451,
  ahnhnaColumnBlock452, ahnhnaColumnBlock453, ahnhnaColumnBlock454, ahnhnaColumnBlock455,
  ahnhnaColumnBlock456, ahnhnaColumnBlock457, ahnhnaColumnBlock458, ahnhnaColumnBlock459,
  ahnhnaColumnBlock460, ahnhnaColumnBlock461, ahnhnaColumnBlock462, ahnhnaColumnBlock463,
  ahnhnaColumnBlock464, ahnhnaColumnBlock465, ahnhnaColumnBlock466, ahnhnaColumnBlock467,
  ahnhnaColumnBlock468, ahnhnaColumnBlock469, ahnhnaColumnBlock470, ahnhnaColumnBlock471,
  ahnhnaColumnBlock472, ahnhnaColumnBlock473, ahnhnaColumnBlock474, ahnhnaColumnBlock475,
  ahnhnaColumnBlock476, ahnhnaColumnBlock477, ahnhnaColumnBlock478, ahnhnaColumnBlock479
], rfl⟩

theorem ahnhnaColumnBundle11_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (440 + i.val)) (ahnhnaColumnBundle11.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock440_checked
  · exact ahnhnaColumnBlock441_checked
  · exact ahnhnaColumnBlock442_checked
  · exact ahnhnaColumnBlock443_checked
  · exact ahnhnaColumnBlock444_checked
  · exact ahnhnaColumnBlock445_checked
  · exact ahnhnaColumnBlock446_checked
  · exact ahnhnaColumnBlock447_checked
  · exact ahnhnaColumnBlock448_checked
  · exact ahnhnaColumnBlock449_checked
  · exact ahnhnaColumnBlock450_checked
  · exact ahnhnaColumnBlock451_checked
  · exact ahnhnaColumnBlock452_checked
  · exact ahnhnaColumnBlock453_checked
  · exact ahnhnaColumnBlock454_checked
  · exact ahnhnaColumnBlock455_checked
  · exact ahnhnaColumnBlock456_checked
  · exact ahnhnaColumnBlock457_checked
  · exact ahnhnaColumnBlock458_checked
  · exact ahnhnaColumnBlock459_checked
  · exact ahnhnaColumnBlock460_checked
  · exact ahnhnaColumnBlock461_checked
  · exact ahnhnaColumnBlock462_checked
  · exact ahnhnaColumnBlock463_checked
  · exact ahnhnaColumnBlock464_checked
  · exact ahnhnaColumnBlock465_checked
  · exact ahnhnaColumnBlock466_checked
  · exact ahnhnaColumnBlock467_checked
  · exact ahnhnaColumnBlock468_checked
  · exact ahnhnaColumnBlock469_checked
  · exact ahnhnaColumnBlock470_checked
  · exact ahnhnaColumnBlock471_checked
  · exact ahnhnaColumnBlock472_checked
  · exact ahnhnaColumnBlock473_checked
  · exact ahnhnaColumnBlock474_checked
  · exact ahnhnaColumnBlock475_checked
  · exact ahnhnaColumnBlock476_checked
  · exact ahnhnaColumnBlock477_checked
  · exact ahnhnaColumnBlock478_checked
  · exact ahnhnaColumnBlock479_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
