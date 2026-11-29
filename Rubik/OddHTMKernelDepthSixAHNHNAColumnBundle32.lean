module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart320
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart321
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart322
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart323
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart324
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart325
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart326
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart327
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart328
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart329
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle32 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1280, ahnhnaColumnBlock1281, ahnhnaColumnBlock1282, ahnhnaColumnBlock1283,
  ahnhnaColumnBlock1284, ahnhnaColumnBlock1285, ahnhnaColumnBlock1286, ahnhnaColumnBlock1287,
  ahnhnaColumnBlock1288, ahnhnaColumnBlock1289, ahnhnaColumnBlock1290, ahnhnaColumnBlock1291,
  ahnhnaColumnBlock1292, ahnhnaColumnBlock1293, ahnhnaColumnBlock1294, ahnhnaColumnBlock1295,
  ahnhnaColumnBlock1296, ahnhnaColumnBlock1297, ahnhnaColumnBlock1298, ahnhnaColumnBlock1299,
  ahnhnaColumnBlock1300, ahnhnaColumnBlock1301, ahnhnaColumnBlock1302, ahnhnaColumnBlock1303,
  ahnhnaColumnBlock1304, ahnhnaColumnBlock1305, ahnhnaColumnBlock1306, ahnhnaColumnBlock1307,
  ahnhnaColumnBlock1308, ahnhnaColumnBlock1309, ahnhnaColumnBlock1310, ahnhnaColumnBlock1311,
  ahnhnaColumnBlock1312, ahnhnaColumnBlock1313, ahnhnaColumnBlock1314, ahnhnaColumnBlock1315,
  ahnhnaColumnBlock1316, ahnhnaColumnBlock1317, ahnhnaColumnBlock1318, ahnhnaColumnBlock1319
], rfl⟩

theorem ahnhnaColumnBundle32_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1280 + i.val)) (ahnhnaColumnBundle32.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1280_checked
  · exact ahnhnaColumnBlock1281_checked
  · exact ahnhnaColumnBlock1282_checked
  · exact ahnhnaColumnBlock1283_checked
  · exact ahnhnaColumnBlock1284_checked
  · exact ahnhnaColumnBlock1285_checked
  · exact ahnhnaColumnBlock1286_checked
  · exact ahnhnaColumnBlock1287_checked
  · exact ahnhnaColumnBlock1288_checked
  · exact ahnhnaColumnBlock1289_checked
  · exact ahnhnaColumnBlock1290_checked
  · exact ahnhnaColumnBlock1291_checked
  · exact ahnhnaColumnBlock1292_checked
  · exact ahnhnaColumnBlock1293_checked
  · exact ahnhnaColumnBlock1294_checked
  · exact ahnhnaColumnBlock1295_checked
  · exact ahnhnaColumnBlock1296_checked
  · exact ahnhnaColumnBlock1297_checked
  · exact ahnhnaColumnBlock1298_checked
  · exact ahnhnaColumnBlock1299_checked
  · exact ahnhnaColumnBlock1300_checked
  · exact ahnhnaColumnBlock1301_checked
  · exact ahnhnaColumnBlock1302_checked
  · exact ahnhnaColumnBlock1303_checked
  · exact ahnhnaColumnBlock1304_checked
  · exact ahnhnaColumnBlock1305_checked
  · exact ahnhnaColumnBlock1306_checked
  · exact ahnhnaColumnBlock1307_checked
  · exact ahnhnaColumnBlock1308_checked
  · exact ahnhnaColumnBlock1309_checked
  · exact ahnhnaColumnBlock1310_checked
  · exact ahnhnaColumnBlock1311_checked
  · exact ahnhnaColumnBlock1312_checked
  · exact ahnhnaColumnBlock1313_checked
  · exact ahnhnaColumnBlock1314_checked
  · exact ahnhnaColumnBlock1315_checked
  · exact ahnhnaColumnBlock1316_checked
  · exact ahnhnaColumnBlock1317_checked
  · exact ahnhnaColumnBlock1318_checked
  · exact ahnhnaColumnBlock1319_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
