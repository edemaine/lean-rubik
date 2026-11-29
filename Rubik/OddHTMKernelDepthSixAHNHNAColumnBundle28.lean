module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart280
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart281
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart282
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart283
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart284
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart285
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart286
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart287
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart288
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart289
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle28 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1120, ahnhnaColumnBlock1121, ahnhnaColumnBlock1122, ahnhnaColumnBlock1123,
  ahnhnaColumnBlock1124, ahnhnaColumnBlock1125, ahnhnaColumnBlock1126, ahnhnaColumnBlock1127,
  ahnhnaColumnBlock1128, ahnhnaColumnBlock1129, ahnhnaColumnBlock1130, ahnhnaColumnBlock1131,
  ahnhnaColumnBlock1132, ahnhnaColumnBlock1133, ahnhnaColumnBlock1134, ahnhnaColumnBlock1135,
  ahnhnaColumnBlock1136, ahnhnaColumnBlock1137, ahnhnaColumnBlock1138, ahnhnaColumnBlock1139,
  ahnhnaColumnBlock1140, ahnhnaColumnBlock1141, ahnhnaColumnBlock1142, ahnhnaColumnBlock1143,
  ahnhnaColumnBlock1144, ahnhnaColumnBlock1145, ahnhnaColumnBlock1146, ahnhnaColumnBlock1147,
  ahnhnaColumnBlock1148, ahnhnaColumnBlock1149, ahnhnaColumnBlock1150, ahnhnaColumnBlock1151,
  ahnhnaColumnBlock1152, ahnhnaColumnBlock1153, ahnhnaColumnBlock1154, ahnhnaColumnBlock1155,
  ahnhnaColumnBlock1156, ahnhnaColumnBlock1157, ahnhnaColumnBlock1158, ahnhnaColumnBlock1159
], rfl⟩

theorem ahnhnaColumnBundle28_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1120 + i.val)) (ahnhnaColumnBundle28.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1120_checked
  · exact ahnhnaColumnBlock1121_checked
  · exact ahnhnaColumnBlock1122_checked
  · exact ahnhnaColumnBlock1123_checked
  · exact ahnhnaColumnBlock1124_checked
  · exact ahnhnaColumnBlock1125_checked
  · exact ahnhnaColumnBlock1126_checked
  · exact ahnhnaColumnBlock1127_checked
  · exact ahnhnaColumnBlock1128_checked
  · exact ahnhnaColumnBlock1129_checked
  · exact ahnhnaColumnBlock1130_checked
  · exact ahnhnaColumnBlock1131_checked
  · exact ahnhnaColumnBlock1132_checked
  · exact ahnhnaColumnBlock1133_checked
  · exact ahnhnaColumnBlock1134_checked
  · exact ahnhnaColumnBlock1135_checked
  · exact ahnhnaColumnBlock1136_checked
  · exact ahnhnaColumnBlock1137_checked
  · exact ahnhnaColumnBlock1138_checked
  · exact ahnhnaColumnBlock1139_checked
  · exact ahnhnaColumnBlock1140_checked
  · exact ahnhnaColumnBlock1141_checked
  · exact ahnhnaColumnBlock1142_checked
  · exact ahnhnaColumnBlock1143_checked
  · exact ahnhnaColumnBlock1144_checked
  · exact ahnhnaColumnBlock1145_checked
  · exact ahnhnaColumnBlock1146_checked
  · exact ahnhnaColumnBlock1147_checked
  · exact ahnhnaColumnBlock1148_checked
  · exact ahnhnaColumnBlock1149_checked
  · exact ahnhnaColumnBlock1150_checked
  · exact ahnhnaColumnBlock1151_checked
  · exact ahnhnaColumnBlock1152_checked
  · exact ahnhnaColumnBlock1153_checked
  · exact ahnhnaColumnBlock1154_checked
  · exact ahnhnaColumnBlock1155_checked
  · exact ahnhnaColumnBlock1156_checked
  · exact ahnhnaColumnBlock1157_checked
  · exact ahnhnaColumnBlock1158_checked
  · exact ahnhnaColumnBlock1159_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
