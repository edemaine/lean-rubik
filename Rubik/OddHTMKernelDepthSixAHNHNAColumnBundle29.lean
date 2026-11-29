module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart290
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart291
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart292
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart293
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart294
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart295
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart296
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart297
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart298
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart299
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle29 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1160, ahnhnaColumnBlock1161, ahnhnaColumnBlock1162, ahnhnaColumnBlock1163,
  ahnhnaColumnBlock1164, ahnhnaColumnBlock1165, ahnhnaColumnBlock1166, ahnhnaColumnBlock1167,
  ahnhnaColumnBlock1168, ahnhnaColumnBlock1169, ahnhnaColumnBlock1170, ahnhnaColumnBlock1171,
  ahnhnaColumnBlock1172, ahnhnaColumnBlock1173, ahnhnaColumnBlock1174, ahnhnaColumnBlock1175,
  ahnhnaColumnBlock1176, ahnhnaColumnBlock1177, ahnhnaColumnBlock1178, ahnhnaColumnBlock1179,
  ahnhnaColumnBlock1180, ahnhnaColumnBlock1181, ahnhnaColumnBlock1182, ahnhnaColumnBlock1183,
  ahnhnaColumnBlock1184, ahnhnaColumnBlock1185, ahnhnaColumnBlock1186, ahnhnaColumnBlock1187,
  ahnhnaColumnBlock1188, ahnhnaColumnBlock1189, ahnhnaColumnBlock1190, ahnhnaColumnBlock1191,
  ahnhnaColumnBlock1192, ahnhnaColumnBlock1193, ahnhnaColumnBlock1194, ahnhnaColumnBlock1195,
  ahnhnaColumnBlock1196, ahnhnaColumnBlock1197, ahnhnaColumnBlock1198, ahnhnaColumnBlock1199
], rfl⟩

theorem ahnhnaColumnBundle29_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1160 + i.val)) (ahnhnaColumnBundle29.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1160_checked
  · exact ahnhnaColumnBlock1161_checked
  · exact ahnhnaColumnBlock1162_checked
  · exact ahnhnaColumnBlock1163_checked
  · exact ahnhnaColumnBlock1164_checked
  · exact ahnhnaColumnBlock1165_checked
  · exact ahnhnaColumnBlock1166_checked
  · exact ahnhnaColumnBlock1167_checked
  · exact ahnhnaColumnBlock1168_checked
  · exact ahnhnaColumnBlock1169_checked
  · exact ahnhnaColumnBlock1170_checked
  · exact ahnhnaColumnBlock1171_checked
  · exact ahnhnaColumnBlock1172_checked
  · exact ahnhnaColumnBlock1173_checked
  · exact ahnhnaColumnBlock1174_checked
  · exact ahnhnaColumnBlock1175_checked
  · exact ahnhnaColumnBlock1176_checked
  · exact ahnhnaColumnBlock1177_checked
  · exact ahnhnaColumnBlock1178_checked
  · exact ahnhnaColumnBlock1179_checked
  · exact ahnhnaColumnBlock1180_checked
  · exact ahnhnaColumnBlock1181_checked
  · exact ahnhnaColumnBlock1182_checked
  · exact ahnhnaColumnBlock1183_checked
  · exact ahnhnaColumnBlock1184_checked
  · exact ahnhnaColumnBlock1185_checked
  · exact ahnhnaColumnBlock1186_checked
  · exact ahnhnaColumnBlock1187_checked
  · exact ahnhnaColumnBlock1188_checked
  · exact ahnhnaColumnBlock1189_checked
  · exact ahnhnaColumnBlock1190_checked
  · exact ahnhnaColumnBlock1191_checked
  · exact ahnhnaColumnBlock1192_checked
  · exact ahnhnaColumnBlock1193_checked
  · exact ahnhnaColumnBlock1194_checked
  · exact ahnhnaColumnBlock1195_checked
  · exact ahnhnaColumnBlock1196_checked
  · exact ahnhnaColumnBlock1197_checked
  · exact ahnhnaColumnBlock1198_checked
  · exact ahnhnaColumnBlock1199_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
