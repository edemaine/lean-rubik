module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart360
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart361
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart362
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart363
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart364
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart365
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart366
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart367
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart368
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart369
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle36 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1440, ahnhnaColumnBlock1441, ahnhnaColumnBlock1442, ahnhnaColumnBlock1443,
  ahnhnaColumnBlock1444, ahnhnaColumnBlock1445, ahnhnaColumnBlock1446, ahnhnaColumnBlock1447,
  ahnhnaColumnBlock1448, ahnhnaColumnBlock1449, ahnhnaColumnBlock1450, ahnhnaColumnBlock1451,
  ahnhnaColumnBlock1452, ahnhnaColumnBlock1453, ahnhnaColumnBlock1454, ahnhnaColumnBlock1455,
  ahnhnaColumnBlock1456, ahnhnaColumnBlock1457, ahnhnaColumnBlock1458, ahnhnaColumnBlock1459,
  ahnhnaColumnBlock1460, ahnhnaColumnBlock1461, ahnhnaColumnBlock1462, ahnhnaColumnBlock1463,
  ahnhnaColumnBlock1464, ahnhnaColumnBlock1465, ahnhnaColumnBlock1466, ahnhnaColumnBlock1467,
  ahnhnaColumnBlock1468, ahnhnaColumnBlock1469, ahnhnaColumnBlock1470, ahnhnaColumnBlock1471,
  ahnhnaColumnBlock1472, ahnhnaColumnBlock1473, ahnhnaColumnBlock1474, ahnhnaColumnBlock1475,
  ahnhnaColumnBlock1476, ahnhnaColumnBlock1477, ahnhnaColumnBlock1478, ahnhnaColumnBlock1479
], rfl⟩

theorem ahnhnaColumnBundle36_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1440 + i.val)) (ahnhnaColumnBundle36.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1440_checked
  · exact ahnhnaColumnBlock1441_checked
  · exact ahnhnaColumnBlock1442_checked
  · exact ahnhnaColumnBlock1443_checked
  · exact ahnhnaColumnBlock1444_checked
  · exact ahnhnaColumnBlock1445_checked
  · exact ahnhnaColumnBlock1446_checked
  · exact ahnhnaColumnBlock1447_checked
  · exact ahnhnaColumnBlock1448_checked
  · exact ahnhnaColumnBlock1449_checked
  · exact ahnhnaColumnBlock1450_checked
  · exact ahnhnaColumnBlock1451_checked
  · exact ahnhnaColumnBlock1452_checked
  · exact ahnhnaColumnBlock1453_checked
  · exact ahnhnaColumnBlock1454_checked
  · exact ahnhnaColumnBlock1455_checked
  · exact ahnhnaColumnBlock1456_checked
  · exact ahnhnaColumnBlock1457_checked
  · exact ahnhnaColumnBlock1458_checked
  · exact ahnhnaColumnBlock1459_checked
  · exact ahnhnaColumnBlock1460_checked
  · exact ahnhnaColumnBlock1461_checked
  · exact ahnhnaColumnBlock1462_checked
  · exact ahnhnaColumnBlock1463_checked
  · exact ahnhnaColumnBlock1464_checked
  · exact ahnhnaColumnBlock1465_checked
  · exact ahnhnaColumnBlock1466_checked
  · exact ahnhnaColumnBlock1467_checked
  · exact ahnhnaColumnBlock1468_checked
  · exact ahnhnaColumnBlock1469_checked
  · exact ahnhnaColumnBlock1470_checked
  · exact ahnhnaColumnBlock1471_checked
  · exact ahnhnaColumnBlock1472_checked
  · exact ahnhnaColumnBlock1473_checked
  · exact ahnhnaColumnBlock1474_checked
  · exact ahnhnaColumnBlock1475_checked
  · exact ahnhnaColumnBlock1476_checked
  · exact ahnhnaColumnBlock1477_checked
  · exact ahnhnaColumnBlock1478_checked
  · exact ahnhnaColumnBlock1479_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
