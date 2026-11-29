module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart190
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart191
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart192
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart193
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart194
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart195
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart196
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart197
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart198
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart199
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle19 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock760, ahnhnaColumnBlock761, ahnhnaColumnBlock762, ahnhnaColumnBlock763,
  ahnhnaColumnBlock764, ahnhnaColumnBlock765, ahnhnaColumnBlock766, ahnhnaColumnBlock767,
  ahnhnaColumnBlock768, ahnhnaColumnBlock769, ahnhnaColumnBlock770, ahnhnaColumnBlock771,
  ahnhnaColumnBlock772, ahnhnaColumnBlock773, ahnhnaColumnBlock774, ahnhnaColumnBlock775,
  ahnhnaColumnBlock776, ahnhnaColumnBlock777, ahnhnaColumnBlock778, ahnhnaColumnBlock779,
  ahnhnaColumnBlock780, ahnhnaColumnBlock781, ahnhnaColumnBlock782, ahnhnaColumnBlock783,
  ahnhnaColumnBlock784, ahnhnaColumnBlock785, ahnhnaColumnBlock786, ahnhnaColumnBlock787,
  ahnhnaColumnBlock788, ahnhnaColumnBlock789, ahnhnaColumnBlock790, ahnhnaColumnBlock791,
  ahnhnaColumnBlock792, ahnhnaColumnBlock793, ahnhnaColumnBlock794, ahnhnaColumnBlock795,
  ahnhnaColumnBlock796, ahnhnaColumnBlock797, ahnhnaColumnBlock798, ahnhnaColumnBlock799
], rfl⟩

theorem ahnhnaColumnBundle19_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (760 + i.val)) (ahnhnaColumnBundle19.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock760_checked
  · exact ahnhnaColumnBlock761_checked
  · exact ahnhnaColumnBlock762_checked
  · exact ahnhnaColumnBlock763_checked
  · exact ahnhnaColumnBlock764_checked
  · exact ahnhnaColumnBlock765_checked
  · exact ahnhnaColumnBlock766_checked
  · exact ahnhnaColumnBlock767_checked
  · exact ahnhnaColumnBlock768_checked
  · exact ahnhnaColumnBlock769_checked
  · exact ahnhnaColumnBlock770_checked
  · exact ahnhnaColumnBlock771_checked
  · exact ahnhnaColumnBlock772_checked
  · exact ahnhnaColumnBlock773_checked
  · exact ahnhnaColumnBlock774_checked
  · exact ahnhnaColumnBlock775_checked
  · exact ahnhnaColumnBlock776_checked
  · exact ahnhnaColumnBlock777_checked
  · exact ahnhnaColumnBlock778_checked
  · exact ahnhnaColumnBlock779_checked
  · exact ahnhnaColumnBlock780_checked
  · exact ahnhnaColumnBlock781_checked
  · exact ahnhnaColumnBlock782_checked
  · exact ahnhnaColumnBlock783_checked
  · exact ahnhnaColumnBlock784_checked
  · exact ahnhnaColumnBlock785_checked
  · exact ahnhnaColumnBlock786_checked
  · exact ahnhnaColumnBlock787_checked
  · exact ahnhnaColumnBlock788_checked
  · exact ahnhnaColumnBlock789_checked
  · exact ahnhnaColumnBlock790_checked
  · exact ahnhnaColumnBlock791_checked
  · exact ahnhnaColumnBlock792_checked
  · exact ahnhnaColumnBlock793_checked
  · exact ahnhnaColumnBlock794_checked
  · exact ahnhnaColumnBlock795_checked
  · exact ahnhnaColumnBlock796_checked
  · exact ahnhnaColumnBlock797_checked
  · exact ahnhnaColumnBlock798_checked
  · exact ahnhnaColumnBlock799_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
