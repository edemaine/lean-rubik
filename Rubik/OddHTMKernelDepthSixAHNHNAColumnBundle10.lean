module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart100
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart101
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart102
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart103
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart104
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart105
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart106
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart107
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart108
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart109
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle10 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock400, ahnhnaColumnBlock401, ahnhnaColumnBlock402, ahnhnaColumnBlock403,
  ahnhnaColumnBlock404, ahnhnaColumnBlock405, ahnhnaColumnBlock406, ahnhnaColumnBlock407,
  ahnhnaColumnBlock408, ahnhnaColumnBlock409, ahnhnaColumnBlock410, ahnhnaColumnBlock411,
  ahnhnaColumnBlock412, ahnhnaColumnBlock413, ahnhnaColumnBlock414, ahnhnaColumnBlock415,
  ahnhnaColumnBlock416, ahnhnaColumnBlock417, ahnhnaColumnBlock418, ahnhnaColumnBlock419,
  ahnhnaColumnBlock420, ahnhnaColumnBlock421, ahnhnaColumnBlock422, ahnhnaColumnBlock423,
  ahnhnaColumnBlock424, ahnhnaColumnBlock425, ahnhnaColumnBlock426, ahnhnaColumnBlock427,
  ahnhnaColumnBlock428, ahnhnaColumnBlock429, ahnhnaColumnBlock430, ahnhnaColumnBlock431,
  ahnhnaColumnBlock432, ahnhnaColumnBlock433, ahnhnaColumnBlock434, ahnhnaColumnBlock435,
  ahnhnaColumnBlock436, ahnhnaColumnBlock437, ahnhnaColumnBlock438, ahnhnaColumnBlock439
], rfl⟩

theorem ahnhnaColumnBundle10_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (400 + i.val)) (ahnhnaColumnBundle10.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock400_checked
  · exact ahnhnaColumnBlock401_checked
  · exact ahnhnaColumnBlock402_checked
  · exact ahnhnaColumnBlock403_checked
  · exact ahnhnaColumnBlock404_checked
  · exact ahnhnaColumnBlock405_checked
  · exact ahnhnaColumnBlock406_checked
  · exact ahnhnaColumnBlock407_checked
  · exact ahnhnaColumnBlock408_checked
  · exact ahnhnaColumnBlock409_checked
  · exact ahnhnaColumnBlock410_checked
  · exact ahnhnaColumnBlock411_checked
  · exact ahnhnaColumnBlock412_checked
  · exact ahnhnaColumnBlock413_checked
  · exact ahnhnaColumnBlock414_checked
  · exact ahnhnaColumnBlock415_checked
  · exact ahnhnaColumnBlock416_checked
  · exact ahnhnaColumnBlock417_checked
  · exact ahnhnaColumnBlock418_checked
  · exact ahnhnaColumnBlock419_checked
  · exact ahnhnaColumnBlock420_checked
  · exact ahnhnaColumnBlock421_checked
  · exact ahnhnaColumnBlock422_checked
  · exact ahnhnaColumnBlock423_checked
  · exact ahnhnaColumnBlock424_checked
  · exact ahnhnaColumnBlock425_checked
  · exact ahnhnaColumnBlock426_checked
  · exact ahnhnaColumnBlock427_checked
  · exact ahnhnaColumnBlock428_checked
  · exact ahnhnaColumnBlock429_checked
  · exact ahnhnaColumnBlock430_checked
  · exact ahnhnaColumnBlock431_checked
  · exact ahnhnaColumnBlock432_checked
  · exact ahnhnaColumnBlock433_checked
  · exact ahnhnaColumnBlock434_checked
  · exact ahnhnaColumnBlock435_checked
  · exact ahnhnaColumnBlock436_checked
  · exact ahnhnaColumnBlock437_checked
  · exact ahnhnaColumnBlock438_checked
  · exact ahnhnaColumnBlock439_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
