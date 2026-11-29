module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart270
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart271
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart272
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart273
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart274
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart275
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart276
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart277
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart278
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart279
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle27 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1080, ahnhnaColumnBlock1081, ahnhnaColumnBlock1082, ahnhnaColumnBlock1083,
  ahnhnaColumnBlock1084, ahnhnaColumnBlock1085, ahnhnaColumnBlock1086, ahnhnaColumnBlock1087,
  ahnhnaColumnBlock1088, ahnhnaColumnBlock1089, ahnhnaColumnBlock1090, ahnhnaColumnBlock1091,
  ahnhnaColumnBlock1092, ahnhnaColumnBlock1093, ahnhnaColumnBlock1094, ahnhnaColumnBlock1095,
  ahnhnaColumnBlock1096, ahnhnaColumnBlock1097, ahnhnaColumnBlock1098, ahnhnaColumnBlock1099,
  ahnhnaColumnBlock1100, ahnhnaColumnBlock1101, ahnhnaColumnBlock1102, ahnhnaColumnBlock1103,
  ahnhnaColumnBlock1104, ahnhnaColumnBlock1105, ahnhnaColumnBlock1106, ahnhnaColumnBlock1107,
  ahnhnaColumnBlock1108, ahnhnaColumnBlock1109, ahnhnaColumnBlock1110, ahnhnaColumnBlock1111,
  ahnhnaColumnBlock1112, ahnhnaColumnBlock1113, ahnhnaColumnBlock1114, ahnhnaColumnBlock1115,
  ahnhnaColumnBlock1116, ahnhnaColumnBlock1117, ahnhnaColumnBlock1118, ahnhnaColumnBlock1119
], rfl⟩

theorem ahnhnaColumnBundle27_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1080 + i.val)) (ahnhnaColumnBundle27.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1080_checked
  · exact ahnhnaColumnBlock1081_checked
  · exact ahnhnaColumnBlock1082_checked
  · exact ahnhnaColumnBlock1083_checked
  · exact ahnhnaColumnBlock1084_checked
  · exact ahnhnaColumnBlock1085_checked
  · exact ahnhnaColumnBlock1086_checked
  · exact ahnhnaColumnBlock1087_checked
  · exact ahnhnaColumnBlock1088_checked
  · exact ahnhnaColumnBlock1089_checked
  · exact ahnhnaColumnBlock1090_checked
  · exact ahnhnaColumnBlock1091_checked
  · exact ahnhnaColumnBlock1092_checked
  · exact ahnhnaColumnBlock1093_checked
  · exact ahnhnaColumnBlock1094_checked
  · exact ahnhnaColumnBlock1095_checked
  · exact ahnhnaColumnBlock1096_checked
  · exact ahnhnaColumnBlock1097_checked
  · exact ahnhnaColumnBlock1098_checked
  · exact ahnhnaColumnBlock1099_checked
  · exact ahnhnaColumnBlock1100_checked
  · exact ahnhnaColumnBlock1101_checked
  · exact ahnhnaColumnBlock1102_checked
  · exact ahnhnaColumnBlock1103_checked
  · exact ahnhnaColumnBlock1104_checked
  · exact ahnhnaColumnBlock1105_checked
  · exact ahnhnaColumnBlock1106_checked
  · exact ahnhnaColumnBlock1107_checked
  · exact ahnhnaColumnBlock1108_checked
  · exact ahnhnaColumnBlock1109_checked
  · exact ahnhnaColumnBlock1110_checked
  · exact ahnhnaColumnBlock1111_checked
  · exact ahnhnaColumnBlock1112_checked
  · exact ahnhnaColumnBlock1113_checked
  · exact ahnhnaColumnBlock1114_checked
  · exact ahnhnaColumnBlock1115_checked
  · exact ahnhnaColumnBlock1116_checked
  · exact ahnhnaColumnBlock1117_checked
  · exact ahnhnaColumnBlock1118_checked
  · exact ahnhnaColumnBlock1119_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
