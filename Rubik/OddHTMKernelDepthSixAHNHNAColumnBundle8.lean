module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart80
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart81
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart82
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart83
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart84
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart85
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart86
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart87
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart88
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart89
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle8 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock320, ahnhnaColumnBlock321, ahnhnaColumnBlock322, ahnhnaColumnBlock323,
  ahnhnaColumnBlock324, ahnhnaColumnBlock325, ahnhnaColumnBlock326, ahnhnaColumnBlock327,
  ahnhnaColumnBlock328, ahnhnaColumnBlock329, ahnhnaColumnBlock330, ahnhnaColumnBlock331,
  ahnhnaColumnBlock332, ahnhnaColumnBlock333, ahnhnaColumnBlock334, ahnhnaColumnBlock335,
  ahnhnaColumnBlock336, ahnhnaColumnBlock337, ahnhnaColumnBlock338, ahnhnaColumnBlock339,
  ahnhnaColumnBlock340, ahnhnaColumnBlock341, ahnhnaColumnBlock342, ahnhnaColumnBlock343,
  ahnhnaColumnBlock344, ahnhnaColumnBlock345, ahnhnaColumnBlock346, ahnhnaColumnBlock347,
  ahnhnaColumnBlock348, ahnhnaColumnBlock349, ahnhnaColumnBlock350, ahnhnaColumnBlock351,
  ahnhnaColumnBlock352, ahnhnaColumnBlock353, ahnhnaColumnBlock354, ahnhnaColumnBlock355,
  ahnhnaColumnBlock356, ahnhnaColumnBlock357, ahnhnaColumnBlock358, ahnhnaColumnBlock359
], rfl⟩

theorem ahnhnaColumnBundle8_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (320 + i.val)) (ahnhnaColumnBundle8.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock320_checked
  · exact ahnhnaColumnBlock321_checked
  · exact ahnhnaColumnBlock322_checked
  · exact ahnhnaColumnBlock323_checked
  · exact ahnhnaColumnBlock324_checked
  · exact ahnhnaColumnBlock325_checked
  · exact ahnhnaColumnBlock326_checked
  · exact ahnhnaColumnBlock327_checked
  · exact ahnhnaColumnBlock328_checked
  · exact ahnhnaColumnBlock329_checked
  · exact ahnhnaColumnBlock330_checked
  · exact ahnhnaColumnBlock331_checked
  · exact ahnhnaColumnBlock332_checked
  · exact ahnhnaColumnBlock333_checked
  · exact ahnhnaColumnBlock334_checked
  · exact ahnhnaColumnBlock335_checked
  · exact ahnhnaColumnBlock336_checked
  · exact ahnhnaColumnBlock337_checked
  · exact ahnhnaColumnBlock338_checked
  · exact ahnhnaColumnBlock339_checked
  · exact ahnhnaColumnBlock340_checked
  · exact ahnhnaColumnBlock341_checked
  · exact ahnhnaColumnBlock342_checked
  · exact ahnhnaColumnBlock343_checked
  · exact ahnhnaColumnBlock344_checked
  · exact ahnhnaColumnBlock345_checked
  · exact ahnhnaColumnBlock346_checked
  · exact ahnhnaColumnBlock347_checked
  · exact ahnhnaColumnBlock348_checked
  · exact ahnhnaColumnBlock349_checked
  · exact ahnhnaColumnBlock350_checked
  · exact ahnhnaColumnBlock351_checked
  · exact ahnhnaColumnBlock352_checked
  · exact ahnhnaColumnBlock353_checked
  · exact ahnhnaColumnBlock354_checked
  · exact ahnhnaColumnBlock355_checked
  · exact ahnhnaColumnBlock356_checked
  · exact ahnhnaColumnBlock357_checked
  · exact ahnhnaColumnBlock358_checked
  · exact ahnhnaColumnBlock359_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
