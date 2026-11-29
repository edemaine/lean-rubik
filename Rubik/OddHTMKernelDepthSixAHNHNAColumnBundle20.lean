module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart200
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart201
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart202
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart203
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart204
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart205
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart206
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart207
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart208
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart209
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle20 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock800, ahnhnaColumnBlock801, ahnhnaColumnBlock802, ahnhnaColumnBlock803,
  ahnhnaColumnBlock804, ahnhnaColumnBlock805, ahnhnaColumnBlock806, ahnhnaColumnBlock807,
  ahnhnaColumnBlock808, ahnhnaColumnBlock809, ahnhnaColumnBlock810, ahnhnaColumnBlock811,
  ahnhnaColumnBlock812, ahnhnaColumnBlock813, ahnhnaColumnBlock814, ahnhnaColumnBlock815,
  ahnhnaColumnBlock816, ahnhnaColumnBlock817, ahnhnaColumnBlock818, ahnhnaColumnBlock819,
  ahnhnaColumnBlock820, ahnhnaColumnBlock821, ahnhnaColumnBlock822, ahnhnaColumnBlock823,
  ahnhnaColumnBlock824, ahnhnaColumnBlock825, ahnhnaColumnBlock826, ahnhnaColumnBlock827,
  ahnhnaColumnBlock828, ahnhnaColumnBlock829, ahnhnaColumnBlock830, ahnhnaColumnBlock831,
  ahnhnaColumnBlock832, ahnhnaColumnBlock833, ahnhnaColumnBlock834, ahnhnaColumnBlock835,
  ahnhnaColumnBlock836, ahnhnaColumnBlock837, ahnhnaColumnBlock838, ahnhnaColumnBlock839
], rfl⟩

theorem ahnhnaColumnBundle20_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (800 + i.val)) (ahnhnaColumnBundle20.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock800_checked
  · exact ahnhnaColumnBlock801_checked
  · exact ahnhnaColumnBlock802_checked
  · exact ahnhnaColumnBlock803_checked
  · exact ahnhnaColumnBlock804_checked
  · exact ahnhnaColumnBlock805_checked
  · exact ahnhnaColumnBlock806_checked
  · exact ahnhnaColumnBlock807_checked
  · exact ahnhnaColumnBlock808_checked
  · exact ahnhnaColumnBlock809_checked
  · exact ahnhnaColumnBlock810_checked
  · exact ahnhnaColumnBlock811_checked
  · exact ahnhnaColumnBlock812_checked
  · exact ahnhnaColumnBlock813_checked
  · exact ahnhnaColumnBlock814_checked
  · exact ahnhnaColumnBlock815_checked
  · exact ahnhnaColumnBlock816_checked
  · exact ahnhnaColumnBlock817_checked
  · exact ahnhnaColumnBlock818_checked
  · exact ahnhnaColumnBlock819_checked
  · exact ahnhnaColumnBlock820_checked
  · exact ahnhnaColumnBlock821_checked
  · exact ahnhnaColumnBlock822_checked
  · exact ahnhnaColumnBlock823_checked
  · exact ahnhnaColumnBlock824_checked
  · exact ahnhnaColumnBlock825_checked
  · exact ahnhnaColumnBlock826_checked
  · exact ahnhnaColumnBlock827_checked
  · exact ahnhnaColumnBlock828_checked
  · exact ahnhnaColumnBlock829_checked
  · exact ahnhnaColumnBlock830_checked
  · exact ahnhnaColumnBlock831_checked
  · exact ahnhnaColumnBlock832_checked
  · exact ahnhnaColumnBlock833_checked
  · exact ahnhnaColumnBlock834_checked
  · exact ahnhnaColumnBlock835_checked
  · exact ahnhnaColumnBlock836_checked
  · exact ahnhnaColumnBlock837_checked
  · exact ahnhnaColumnBlock838_checked
  · exact ahnhnaColumnBlock839_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
