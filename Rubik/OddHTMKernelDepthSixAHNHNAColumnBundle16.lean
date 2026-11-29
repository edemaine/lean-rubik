module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart160
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart161
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart162
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart163
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart164
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart165
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart166
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart167
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart168
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart169
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle16 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock640, ahnhnaColumnBlock641, ahnhnaColumnBlock642, ahnhnaColumnBlock643,
  ahnhnaColumnBlock644, ahnhnaColumnBlock645, ahnhnaColumnBlock646, ahnhnaColumnBlock647,
  ahnhnaColumnBlock648, ahnhnaColumnBlock649, ahnhnaColumnBlock650, ahnhnaColumnBlock651,
  ahnhnaColumnBlock652, ahnhnaColumnBlock653, ahnhnaColumnBlock654, ahnhnaColumnBlock655,
  ahnhnaColumnBlock656, ahnhnaColumnBlock657, ahnhnaColumnBlock658, ahnhnaColumnBlock659,
  ahnhnaColumnBlock660, ahnhnaColumnBlock661, ahnhnaColumnBlock662, ahnhnaColumnBlock663,
  ahnhnaColumnBlock664, ahnhnaColumnBlock665, ahnhnaColumnBlock666, ahnhnaColumnBlock667,
  ahnhnaColumnBlock668, ahnhnaColumnBlock669, ahnhnaColumnBlock670, ahnhnaColumnBlock671,
  ahnhnaColumnBlock672, ahnhnaColumnBlock673, ahnhnaColumnBlock674, ahnhnaColumnBlock675,
  ahnhnaColumnBlock676, ahnhnaColumnBlock677, ahnhnaColumnBlock678, ahnhnaColumnBlock679
], rfl⟩

theorem ahnhnaColumnBundle16_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (640 + i.val)) (ahnhnaColumnBundle16.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock640_checked
  · exact ahnhnaColumnBlock641_checked
  · exact ahnhnaColumnBlock642_checked
  · exact ahnhnaColumnBlock643_checked
  · exact ahnhnaColumnBlock644_checked
  · exact ahnhnaColumnBlock645_checked
  · exact ahnhnaColumnBlock646_checked
  · exact ahnhnaColumnBlock647_checked
  · exact ahnhnaColumnBlock648_checked
  · exact ahnhnaColumnBlock649_checked
  · exact ahnhnaColumnBlock650_checked
  · exact ahnhnaColumnBlock651_checked
  · exact ahnhnaColumnBlock652_checked
  · exact ahnhnaColumnBlock653_checked
  · exact ahnhnaColumnBlock654_checked
  · exact ahnhnaColumnBlock655_checked
  · exact ahnhnaColumnBlock656_checked
  · exact ahnhnaColumnBlock657_checked
  · exact ahnhnaColumnBlock658_checked
  · exact ahnhnaColumnBlock659_checked
  · exact ahnhnaColumnBlock660_checked
  · exact ahnhnaColumnBlock661_checked
  · exact ahnhnaColumnBlock662_checked
  · exact ahnhnaColumnBlock663_checked
  · exact ahnhnaColumnBlock664_checked
  · exact ahnhnaColumnBlock665_checked
  · exact ahnhnaColumnBlock666_checked
  · exact ahnhnaColumnBlock667_checked
  · exact ahnhnaColumnBlock668_checked
  · exact ahnhnaColumnBlock669_checked
  · exact ahnhnaColumnBlock670_checked
  · exact ahnhnaColumnBlock671_checked
  · exact ahnhnaColumnBlock672_checked
  · exact ahnhnaColumnBlock673_checked
  · exact ahnhnaColumnBlock674_checked
  · exact ahnhnaColumnBlock675_checked
  · exact ahnhnaColumnBlock676_checked
  · exact ahnhnaColumnBlock677_checked
  · exact ahnhnaColumnBlock678_checked
  · exact ahnhnaColumnBlock679_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
