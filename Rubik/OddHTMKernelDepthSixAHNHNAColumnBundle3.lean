module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart30
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart31
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart32
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart33
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart34
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart35
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart36
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart37
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart38
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart39
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle3 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock120, ahnhnaColumnBlock121, ahnhnaColumnBlock122, ahnhnaColumnBlock123,
  ahnhnaColumnBlock124, ahnhnaColumnBlock125, ahnhnaColumnBlock126, ahnhnaColumnBlock127,
  ahnhnaColumnBlock128, ahnhnaColumnBlock129, ahnhnaColumnBlock130, ahnhnaColumnBlock131,
  ahnhnaColumnBlock132, ahnhnaColumnBlock133, ahnhnaColumnBlock134, ahnhnaColumnBlock135,
  ahnhnaColumnBlock136, ahnhnaColumnBlock137, ahnhnaColumnBlock138, ahnhnaColumnBlock139,
  ahnhnaColumnBlock140, ahnhnaColumnBlock141, ahnhnaColumnBlock142, ahnhnaColumnBlock143,
  ahnhnaColumnBlock144, ahnhnaColumnBlock145, ahnhnaColumnBlock146, ahnhnaColumnBlock147,
  ahnhnaColumnBlock148, ahnhnaColumnBlock149, ahnhnaColumnBlock150, ahnhnaColumnBlock151,
  ahnhnaColumnBlock152, ahnhnaColumnBlock153, ahnhnaColumnBlock154, ahnhnaColumnBlock155,
  ahnhnaColumnBlock156, ahnhnaColumnBlock157, ahnhnaColumnBlock158, ahnhnaColumnBlock159
], rfl⟩

theorem ahnhnaColumnBundle3_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (120 + i.val)) (ahnhnaColumnBundle3.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock120_checked
  · exact ahnhnaColumnBlock121_checked
  · exact ahnhnaColumnBlock122_checked
  · exact ahnhnaColumnBlock123_checked
  · exact ahnhnaColumnBlock124_checked
  · exact ahnhnaColumnBlock125_checked
  · exact ahnhnaColumnBlock126_checked
  · exact ahnhnaColumnBlock127_checked
  · exact ahnhnaColumnBlock128_checked
  · exact ahnhnaColumnBlock129_checked
  · exact ahnhnaColumnBlock130_checked
  · exact ahnhnaColumnBlock131_checked
  · exact ahnhnaColumnBlock132_checked
  · exact ahnhnaColumnBlock133_checked
  · exact ahnhnaColumnBlock134_checked
  · exact ahnhnaColumnBlock135_checked
  · exact ahnhnaColumnBlock136_checked
  · exact ahnhnaColumnBlock137_checked
  · exact ahnhnaColumnBlock138_checked
  · exact ahnhnaColumnBlock139_checked
  · exact ahnhnaColumnBlock140_checked
  · exact ahnhnaColumnBlock141_checked
  · exact ahnhnaColumnBlock142_checked
  · exact ahnhnaColumnBlock143_checked
  · exact ahnhnaColumnBlock144_checked
  · exact ahnhnaColumnBlock145_checked
  · exact ahnhnaColumnBlock146_checked
  · exact ahnhnaColumnBlock147_checked
  · exact ahnhnaColumnBlock148_checked
  · exact ahnhnaColumnBlock149_checked
  · exact ahnhnaColumnBlock150_checked
  · exact ahnhnaColumnBlock151_checked
  · exact ahnhnaColumnBlock152_checked
  · exact ahnhnaColumnBlock153_checked
  · exact ahnhnaColumnBlock154_checked
  · exact ahnhnaColumnBlock155_checked
  · exact ahnhnaColumnBlock156_checked
  · exact ahnhnaColumnBlock157_checked
  · exact ahnhnaColumnBlock158_checked
  · exact ahnhnaColumnBlock159_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
