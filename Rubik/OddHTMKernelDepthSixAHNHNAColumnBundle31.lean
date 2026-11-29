module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart310
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart311
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart312
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart313
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart314
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart315
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart316
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart317
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart318
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart319
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle31 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1240, ahnhnaColumnBlock1241, ahnhnaColumnBlock1242, ahnhnaColumnBlock1243,
  ahnhnaColumnBlock1244, ahnhnaColumnBlock1245, ahnhnaColumnBlock1246, ahnhnaColumnBlock1247,
  ahnhnaColumnBlock1248, ahnhnaColumnBlock1249, ahnhnaColumnBlock1250, ahnhnaColumnBlock1251,
  ahnhnaColumnBlock1252, ahnhnaColumnBlock1253, ahnhnaColumnBlock1254, ahnhnaColumnBlock1255,
  ahnhnaColumnBlock1256, ahnhnaColumnBlock1257, ahnhnaColumnBlock1258, ahnhnaColumnBlock1259,
  ahnhnaColumnBlock1260, ahnhnaColumnBlock1261, ahnhnaColumnBlock1262, ahnhnaColumnBlock1263,
  ahnhnaColumnBlock1264, ahnhnaColumnBlock1265, ahnhnaColumnBlock1266, ahnhnaColumnBlock1267,
  ahnhnaColumnBlock1268, ahnhnaColumnBlock1269, ahnhnaColumnBlock1270, ahnhnaColumnBlock1271,
  ahnhnaColumnBlock1272, ahnhnaColumnBlock1273, ahnhnaColumnBlock1274, ahnhnaColumnBlock1275,
  ahnhnaColumnBlock1276, ahnhnaColumnBlock1277, ahnhnaColumnBlock1278, ahnhnaColumnBlock1279
], rfl⟩

theorem ahnhnaColumnBundle31_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1240 + i.val)) (ahnhnaColumnBundle31.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1240_checked
  · exact ahnhnaColumnBlock1241_checked
  · exact ahnhnaColumnBlock1242_checked
  · exact ahnhnaColumnBlock1243_checked
  · exact ahnhnaColumnBlock1244_checked
  · exact ahnhnaColumnBlock1245_checked
  · exact ahnhnaColumnBlock1246_checked
  · exact ahnhnaColumnBlock1247_checked
  · exact ahnhnaColumnBlock1248_checked
  · exact ahnhnaColumnBlock1249_checked
  · exact ahnhnaColumnBlock1250_checked
  · exact ahnhnaColumnBlock1251_checked
  · exact ahnhnaColumnBlock1252_checked
  · exact ahnhnaColumnBlock1253_checked
  · exact ahnhnaColumnBlock1254_checked
  · exact ahnhnaColumnBlock1255_checked
  · exact ahnhnaColumnBlock1256_checked
  · exact ahnhnaColumnBlock1257_checked
  · exact ahnhnaColumnBlock1258_checked
  · exact ahnhnaColumnBlock1259_checked
  · exact ahnhnaColumnBlock1260_checked
  · exact ahnhnaColumnBlock1261_checked
  · exact ahnhnaColumnBlock1262_checked
  · exact ahnhnaColumnBlock1263_checked
  · exact ahnhnaColumnBlock1264_checked
  · exact ahnhnaColumnBlock1265_checked
  · exact ahnhnaColumnBlock1266_checked
  · exact ahnhnaColumnBlock1267_checked
  · exact ahnhnaColumnBlock1268_checked
  · exact ahnhnaColumnBlock1269_checked
  · exact ahnhnaColumnBlock1270_checked
  · exact ahnhnaColumnBlock1271_checked
  · exact ahnhnaColumnBlock1272_checked
  · exact ahnhnaColumnBlock1273_checked
  · exact ahnhnaColumnBlock1274_checked
  · exact ahnhnaColumnBlock1275_checked
  · exact ahnhnaColumnBlock1276_checked
  · exact ahnhnaColumnBlock1277_checked
  · exact ahnhnaColumnBlock1278_checked
  · exact ahnhnaColumnBlock1279_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
