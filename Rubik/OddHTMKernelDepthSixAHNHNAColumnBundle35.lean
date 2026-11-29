module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart350
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart351
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart352
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart353
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart354
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart355
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart356
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart357
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart358
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart359
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle35 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1400, ahnhnaColumnBlock1401, ahnhnaColumnBlock1402, ahnhnaColumnBlock1403,
  ahnhnaColumnBlock1404, ahnhnaColumnBlock1405, ahnhnaColumnBlock1406, ahnhnaColumnBlock1407,
  ahnhnaColumnBlock1408, ahnhnaColumnBlock1409, ahnhnaColumnBlock1410, ahnhnaColumnBlock1411,
  ahnhnaColumnBlock1412, ahnhnaColumnBlock1413, ahnhnaColumnBlock1414, ahnhnaColumnBlock1415,
  ahnhnaColumnBlock1416, ahnhnaColumnBlock1417, ahnhnaColumnBlock1418, ahnhnaColumnBlock1419,
  ahnhnaColumnBlock1420, ahnhnaColumnBlock1421, ahnhnaColumnBlock1422, ahnhnaColumnBlock1423,
  ahnhnaColumnBlock1424, ahnhnaColumnBlock1425, ahnhnaColumnBlock1426, ahnhnaColumnBlock1427,
  ahnhnaColumnBlock1428, ahnhnaColumnBlock1429, ahnhnaColumnBlock1430, ahnhnaColumnBlock1431,
  ahnhnaColumnBlock1432, ahnhnaColumnBlock1433, ahnhnaColumnBlock1434, ahnhnaColumnBlock1435,
  ahnhnaColumnBlock1436, ahnhnaColumnBlock1437, ahnhnaColumnBlock1438, ahnhnaColumnBlock1439
], rfl⟩

theorem ahnhnaColumnBundle35_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1400 + i.val)) (ahnhnaColumnBundle35.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1400_checked
  · exact ahnhnaColumnBlock1401_checked
  · exact ahnhnaColumnBlock1402_checked
  · exact ahnhnaColumnBlock1403_checked
  · exact ahnhnaColumnBlock1404_checked
  · exact ahnhnaColumnBlock1405_checked
  · exact ahnhnaColumnBlock1406_checked
  · exact ahnhnaColumnBlock1407_checked
  · exact ahnhnaColumnBlock1408_checked
  · exact ahnhnaColumnBlock1409_checked
  · exact ahnhnaColumnBlock1410_checked
  · exact ahnhnaColumnBlock1411_checked
  · exact ahnhnaColumnBlock1412_checked
  · exact ahnhnaColumnBlock1413_checked
  · exact ahnhnaColumnBlock1414_checked
  · exact ahnhnaColumnBlock1415_checked
  · exact ahnhnaColumnBlock1416_checked
  · exact ahnhnaColumnBlock1417_checked
  · exact ahnhnaColumnBlock1418_checked
  · exact ahnhnaColumnBlock1419_checked
  · exact ahnhnaColumnBlock1420_checked
  · exact ahnhnaColumnBlock1421_checked
  · exact ahnhnaColumnBlock1422_checked
  · exact ahnhnaColumnBlock1423_checked
  · exact ahnhnaColumnBlock1424_checked
  · exact ahnhnaColumnBlock1425_checked
  · exact ahnhnaColumnBlock1426_checked
  · exact ahnhnaColumnBlock1427_checked
  · exact ahnhnaColumnBlock1428_checked
  · exact ahnhnaColumnBlock1429_checked
  · exact ahnhnaColumnBlock1430_checked
  · exact ahnhnaColumnBlock1431_checked
  · exact ahnhnaColumnBlock1432_checked
  · exact ahnhnaColumnBlock1433_checked
  · exact ahnhnaColumnBlock1434_checked
  · exact ahnhnaColumnBlock1435_checked
  · exact ahnhnaColumnBlock1436_checked
  · exact ahnhnaColumnBlock1437_checked
  · exact ahnhnaColumnBlock1438_checked
  · exact ahnhnaColumnBlock1439_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
