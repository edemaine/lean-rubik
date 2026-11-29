module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart330
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart331
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart332
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart333
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart334
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart335
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart336
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart337
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart338
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart339
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle33 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1320, ahnhnaColumnBlock1321, ahnhnaColumnBlock1322, ahnhnaColumnBlock1323,
  ahnhnaColumnBlock1324, ahnhnaColumnBlock1325, ahnhnaColumnBlock1326, ahnhnaColumnBlock1327,
  ahnhnaColumnBlock1328, ahnhnaColumnBlock1329, ahnhnaColumnBlock1330, ahnhnaColumnBlock1331,
  ahnhnaColumnBlock1332, ahnhnaColumnBlock1333, ahnhnaColumnBlock1334, ahnhnaColumnBlock1335,
  ahnhnaColumnBlock1336, ahnhnaColumnBlock1337, ahnhnaColumnBlock1338, ahnhnaColumnBlock1339,
  ahnhnaColumnBlock1340, ahnhnaColumnBlock1341, ahnhnaColumnBlock1342, ahnhnaColumnBlock1343,
  ahnhnaColumnBlock1344, ahnhnaColumnBlock1345, ahnhnaColumnBlock1346, ahnhnaColumnBlock1347,
  ahnhnaColumnBlock1348, ahnhnaColumnBlock1349, ahnhnaColumnBlock1350, ahnhnaColumnBlock1351,
  ahnhnaColumnBlock1352, ahnhnaColumnBlock1353, ahnhnaColumnBlock1354, ahnhnaColumnBlock1355,
  ahnhnaColumnBlock1356, ahnhnaColumnBlock1357, ahnhnaColumnBlock1358, ahnhnaColumnBlock1359
], rfl⟩

theorem ahnhnaColumnBundle33_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1320 + i.val)) (ahnhnaColumnBundle33.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1320_checked
  · exact ahnhnaColumnBlock1321_checked
  · exact ahnhnaColumnBlock1322_checked
  · exact ahnhnaColumnBlock1323_checked
  · exact ahnhnaColumnBlock1324_checked
  · exact ahnhnaColumnBlock1325_checked
  · exact ahnhnaColumnBlock1326_checked
  · exact ahnhnaColumnBlock1327_checked
  · exact ahnhnaColumnBlock1328_checked
  · exact ahnhnaColumnBlock1329_checked
  · exact ahnhnaColumnBlock1330_checked
  · exact ahnhnaColumnBlock1331_checked
  · exact ahnhnaColumnBlock1332_checked
  · exact ahnhnaColumnBlock1333_checked
  · exact ahnhnaColumnBlock1334_checked
  · exact ahnhnaColumnBlock1335_checked
  · exact ahnhnaColumnBlock1336_checked
  · exact ahnhnaColumnBlock1337_checked
  · exact ahnhnaColumnBlock1338_checked
  · exact ahnhnaColumnBlock1339_checked
  · exact ahnhnaColumnBlock1340_checked
  · exact ahnhnaColumnBlock1341_checked
  · exact ahnhnaColumnBlock1342_checked
  · exact ahnhnaColumnBlock1343_checked
  · exact ahnhnaColumnBlock1344_checked
  · exact ahnhnaColumnBlock1345_checked
  · exact ahnhnaColumnBlock1346_checked
  · exact ahnhnaColumnBlock1347_checked
  · exact ahnhnaColumnBlock1348_checked
  · exact ahnhnaColumnBlock1349_checked
  · exact ahnhnaColumnBlock1350_checked
  · exact ahnhnaColumnBlock1351_checked
  · exact ahnhnaColumnBlock1352_checked
  · exact ahnhnaColumnBlock1353_checked
  · exact ahnhnaColumnBlock1354_checked
  · exact ahnhnaColumnBlock1355_checked
  · exact ahnhnaColumnBlock1356_checked
  · exact ahnhnaColumnBlock1357_checked
  · exact ahnhnaColumnBlock1358_checked
  · exact ahnhnaColumnBlock1359_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
