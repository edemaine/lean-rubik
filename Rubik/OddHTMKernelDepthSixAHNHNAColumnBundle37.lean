module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart370
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart371
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart372
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart373
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart374
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart375
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart376
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart377
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart378
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart379
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle37 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1480, ahnhnaColumnBlock1481, ahnhnaColumnBlock1482, ahnhnaColumnBlock1483,
  ahnhnaColumnBlock1484, ahnhnaColumnBlock1485, ahnhnaColumnBlock1486, ahnhnaColumnBlock1487,
  ahnhnaColumnBlock1488, ahnhnaColumnBlock1489, ahnhnaColumnBlock1490, ahnhnaColumnBlock1491,
  ahnhnaColumnBlock1492, ahnhnaColumnBlock1493, ahnhnaColumnBlock1494, ahnhnaColumnBlock1495,
  ahnhnaColumnBlock1496, ahnhnaColumnBlock1497, ahnhnaColumnBlock1498, ahnhnaColumnBlock1499,
  ahnhnaColumnBlock1500, ahnhnaColumnBlock1501, ahnhnaColumnBlock1502, ahnhnaColumnBlock1503,
  ahnhnaColumnBlock1504, ahnhnaColumnBlock1505, ahnhnaColumnBlock1506, ahnhnaColumnBlock1507,
  ahnhnaColumnBlock1508, ahnhnaColumnBlock1509, ahnhnaColumnBlock1510, ahnhnaColumnBlock1511,
  ahnhnaColumnBlock1512, ahnhnaColumnBlock1513, ahnhnaColumnBlock1514, ahnhnaColumnBlock1515,
  ahnhnaColumnBlock1516, ahnhnaColumnBlock1517, ahnhnaColumnBlock1518, ahnhnaColumnBlock1519
], rfl⟩

theorem ahnhnaColumnBundle37_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1480 + i.val)) (ahnhnaColumnBundle37.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1480_checked
  · exact ahnhnaColumnBlock1481_checked
  · exact ahnhnaColumnBlock1482_checked
  · exact ahnhnaColumnBlock1483_checked
  · exact ahnhnaColumnBlock1484_checked
  · exact ahnhnaColumnBlock1485_checked
  · exact ahnhnaColumnBlock1486_checked
  · exact ahnhnaColumnBlock1487_checked
  · exact ahnhnaColumnBlock1488_checked
  · exact ahnhnaColumnBlock1489_checked
  · exact ahnhnaColumnBlock1490_checked
  · exact ahnhnaColumnBlock1491_checked
  · exact ahnhnaColumnBlock1492_checked
  · exact ahnhnaColumnBlock1493_checked
  · exact ahnhnaColumnBlock1494_checked
  · exact ahnhnaColumnBlock1495_checked
  · exact ahnhnaColumnBlock1496_checked
  · exact ahnhnaColumnBlock1497_checked
  · exact ahnhnaColumnBlock1498_checked
  · exact ahnhnaColumnBlock1499_checked
  · exact ahnhnaColumnBlock1500_checked
  · exact ahnhnaColumnBlock1501_checked
  · exact ahnhnaColumnBlock1502_checked
  · exact ahnhnaColumnBlock1503_checked
  · exact ahnhnaColumnBlock1504_checked
  · exact ahnhnaColumnBlock1505_checked
  · exact ahnhnaColumnBlock1506_checked
  · exact ahnhnaColumnBlock1507_checked
  · exact ahnhnaColumnBlock1508_checked
  · exact ahnhnaColumnBlock1509_checked
  · exact ahnhnaColumnBlock1510_checked
  · exact ahnhnaColumnBlock1511_checked
  · exact ahnhnaColumnBlock1512_checked
  · exact ahnhnaColumnBlock1513_checked
  · exact ahnhnaColumnBlock1514_checked
  · exact ahnhnaColumnBlock1515_checked
  · exact ahnhnaColumnBlock1516_checked
  · exact ahnhnaColumnBlock1517_checked
  · exact ahnhnaColumnBlock1518_checked
  · exact ahnhnaColumnBlock1519_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
