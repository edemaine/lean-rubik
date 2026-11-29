module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart10
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart11
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart12
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart13
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart14
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart15
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart16
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart17
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart18
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart19
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle1 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock40, ahnhnaColumnBlock41, ahnhnaColumnBlock42, ahnhnaColumnBlock43,
  ahnhnaColumnBlock44, ahnhnaColumnBlock45, ahnhnaColumnBlock46, ahnhnaColumnBlock47,
  ahnhnaColumnBlock48, ahnhnaColumnBlock49, ahnhnaColumnBlock50, ahnhnaColumnBlock51,
  ahnhnaColumnBlock52, ahnhnaColumnBlock53, ahnhnaColumnBlock54, ahnhnaColumnBlock55,
  ahnhnaColumnBlock56, ahnhnaColumnBlock57, ahnhnaColumnBlock58, ahnhnaColumnBlock59,
  ahnhnaColumnBlock60, ahnhnaColumnBlock61, ahnhnaColumnBlock62, ahnhnaColumnBlock63,
  ahnhnaColumnBlock64, ahnhnaColumnBlock65, ahnhnaColumnBlock66, ahnhnaColumnBlock67,
  ahnhnaColumnBlock68, ahnhnaColumnBlock69, ahnhnaColumnBlock70, ahnhnaColumnBlock71,
  ahnhnaColumnBlock72, ahnhnaColumnBlock73, ahnhnaColumnBlock74, ahnhnaColumnBlock75,
  ahnhnaColumnBlock76, ahnhnaColumnBlock77, ahnhnaColumnBlock78, ahnhnaColumnBlock79
], rfl⟩

theorem ahnhnaColumnBundle1_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (40 + i.val)) (ahnhnaColumnBundle1.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock40_checked
  · exact ahnhnaColumnBlock41_checked
  · exact ahnhnaColumnBlock42_checked
  · exact ahnhnaColumnBlock43_checked
  · exact ahnhnaColumnBlock44_checked
  · exact ahnhnaColumnBlock45_checked
  · exact ahnhnaColumnBlock46_checked
  · exact ahnhnaColumnBlock47_checked
  · exact ahnhnaColumnBlock48_checked
  · exact ahnhnaColumnBlock49_checked
  · exact ahnhnaColumnBlock50_checked
  · exact ahnhnaColumnBlock51_checked
  · exact ahnhnaColumnBlock52_checked
  · exact ahnhnaColumnBlock53_checked
  · exact ahnhnaColumnBlock54_checked
  · exact ahnhnaColumnBlock55_checked
  · exact ahnhnaColumnBlock56_checked
  · exact ahnhnaColumnBlock57_checked
  · exact ahnhnaColumnBlock58_checked
  · exact ahnhnaColumnBlock59_checked
  · exact ahnhnaColumnBlock60_checked
  · exact ahnhnaColumnBlock61_checked
  · exact ahnhnaColumnBlock62_checked
  · exact ahnhnaColumnBlock63_checked
  · exact ahnhnaColumnBlock64_checked
  · exact ahnhnaColumnBlock65_checked
  · exact ahnhnaColumnBlock66_checked
  · exact ahnhnaColumnBlock67_checked
  · exact ahnhnaColumnBlock68_checked
  · exact ahnhnaColumnBlock69_checked
  · exact ahnhnaColumnBlock70_checked
  · exact ahnhnaColumnBlock71_checked
  · exact ahnhnaColumnBlock72_checked
  · exact ahnhnaColumnBlock73_checked
  · exact ahnhnaColumnBlock74_checked
  · exact ahnhnaColumnBlock75_checked
  · exact ahnhnaColumnBlock76_checked
  · exact ahnhnaColumnBlock77_checked
  · exact ahnhnaColumnBlock78_checked
  · exact ahnhnaColumnBlock79_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
