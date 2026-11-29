module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart20
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart21
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart22
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart23
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart24
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart25
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart26
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart27
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart28
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart29
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle2 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock80, ahnhnaColumnBlock81, ahnhnaColumnBlock82, ahnhnaColumnBlock83,
  ahnhnaColumnBlock84, ahnhnaColumnBlock85, ahnhnaColumnBlock86, ahnhnaColumnBlock87,
  ahnhnaColumnBlock88, ahnhnaColumnBlock89, ahnhnaColumnBlock90, ahnhnaColumnBlock91,
  ahnhnaColumnBlock92, ahnhnaColumnBlock93, ahnhnaColumnBlock94, ahnhnaColumnBlock95,
  ahnhnaColumnBlock96, ahnhnaColumnBlock97, ahnhnaColumnBlock98, ahnhnaColumnBlock99,
  ahnhnaColumnBlock100, ahnhnaColumnBlock101, ahnhnaColumnBlock102, ahnhnaColumnBlock103,
  ahnhnaColumnBlock104, ahnhnaColumnBlock105, ahnhnaColumnBlock106, ahnhnaColumnBlock107,
  ahnhnaColumnBlock108, ahnhnaColumnBlock109, ahnhnaColumnBlock110, ahnhnaColumnBlock111,
  ahnhnaColumnBlock112, ahnhnaColumnBlock113, ahnhnaColumnBlock114, ahnhnaColumnBlock115,
  ahnhnaColumnBlock116, ahnhnaColumnBlock117, ahnhnaColumnBlock118, ahnhnaColumnBlock119
], rfl⟩

theorem ahnhnaColumnBundle2_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (80 + i.val)) (ahnhnaColumnBundle2.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock80_checked
  · exact ahnhnaColumnBlock81_checked
  · exact ahnhnaColumnBlock82_checked
  · exact ahnhnaColumnBlock83_checked
  · exact ahnhnaColumnBlock84_checked
  · exact ahnhnaColumnBlock85_checked
  · exact ahnhnaColumnBlock86_checked
  · exact ahnhnaColumnBlock87_checked
  · exact ahnhnaColumnBlock88_checked
  · exact ahnhnaColumnBlock89_checked
  · exact ahnhnaColumnBlock90_checked
  · exact ahnhnaColumnBlock91_checked
  · exact ahnhnaColumnBlock92_checked
  · exact ahnhnaColumnBlock93_checked
  · exact ahnhnaColumnBlock94_checked
  · exact ahnhnaColumnBlock95_checked
  · exact ahnhnaColumnBlock96_checked
  · exact ahnhnaColumnBlock97_checked
  · exact ahnhnaColumnBlock98_checked
  · exact ahnhnaColumnBlock99_checked
  · exact ahnhnaColumnBlock100_checked
  · exact ahnhnaColumnBlock101_checked
  · exact ahnhnaColumnBlock102_checked
  · exact ahnhnaColumnBlock103_checked
  · exact ahnhnaColumnBlock104_checked
  · exact ahnhnaColumnBlock105_checked
  · exact ahnhnaColumnBlock106_checked
  · exact ahnhnaColumnBlock107_checked
  · exact ahnhnaColumnBlock108_checked
  · exact ahnhnaColumnBlock109_checked
  · exact ahnhnaColumnBlock110_checked
  · exact ahnhnaColumnBlock111_checked
  · exact ahnhnaColumnBlock112_checked
  · exact ahnhnaColumnBlock113_checked
  · exact ahnhnaColumnBlock114_checked
  · exact ahnhnaColumnBlock115_checked
  · exact ahnhnaColumnBlock116_checked
  · exact ahnhnaColumnBlock117_checked
  · exact ahnhnaColumnBlock118_checked
  · exact ahnhnaColumnBlock119_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
