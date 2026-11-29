module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart380
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart381
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart382
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart383
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart384
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart385
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart386
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart387
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart388
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart389
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle38 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1520, ahnhnaColumnBlock1521, ahnhnaColumnBlock1522, ahnhnaColumnBlock1523,
  ahnhnaColumnBlock1524, ahnhnaColumnBlock1525, ahnhnaColumnBlock1526, ahnhnaColumnBlock1527,
  ahnhnaColumnBlock1528, ahnhnaColumnBlock1529, ahnhnaColumnBlock1530, ahnhnaColumnBlock1531,
  ahnhnaColumnBlock1532, ahnhnaColumnBlock1533, ahnhnaColumnBlock1534, ahnhnaColumnBlock1535,
  ahnhnaColumnBlock1536, ahnhnaColumnBlock1537, ahnhnaColumnBlock1538, ahnhnaColumnBlock1539,
  ahnhnaColumnBlock1540, ahnhnaColumnBlock1541, ahnhnaColumnBlock1542, ahnhnaColumnBlock1543,
  ahnhnaColumnBlock1544, ahnhnaColumnBlock1545, ahnhnaColumnBlock1546, ahnhnaColumnBlock1547,
  ahnhnaColumnBlock1548, ahnhnaColumnBlock1549, ahnhnaColumnBlock1550, ahnhnaColumnBlock1551,
  ahnhnaColumnBlock1552, ahnhnaColumnBlock1553, ahnhnaColumnBlock1554, ahnhnaColumnBlock1555,
  ahnhnaColumnBlock1556, ahnhnaColumnBlock1557, ahnhnaColumnBlock1558, ahnhnaColumnBlock1559
], rfl⟩

theorem ahnhnaColumnBundle38_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1520 + i.val)) (ahnhnaColumnBundle38.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1520_checked
  · exact ahnhnaColumnBlock1521_checked
  · exact ahnhnaColumnBlock1522_checked
  · exact ahnhnaColumnBlock1523_checked
  · exact ahnhnaColumnBlock1524_checked
  · exact ahnhnaColumnBlock1525_checked
  · exact ahnhnaColumnBlock1526_checked
  · exact ahnhnaColumnBlock1527_checked
  · exact ahnhnaColumnBlock1528_checked
  · exact ahnhnaColumnBlock1529_checked
  · exact ahnhnaColumnBlock1530_checked
  · exact ahnhnaColumnBlock1531_checked
  · exact ahnhnaColumnBlock1532_checked
  · exact ahnhnaColumnBlock1533_checked
  · exact ahnhnaColumnBlock1534_checked
  · exact ahnhnaColumnBlock1535_checked
  · exact ahnhnaColumnBlock1536_checked
  · exact ahnhnaColumnBlock1537_checked
  · exact ahnhnaColumnBlock1538_checked
  · exact ahnhnaColumnBlock1539_checked
  · exact ahnhnaColumnBlock1540_checked
  · exact ahnhnaColumnBlock1541_checked
  · exact ahnhnaColumnBlock1542_checked
  · exact ahnhnaColumnBlock1543_checked
  · exact ahnhnaColumnBlock1544_checked
  · exact ahnhnaColumnBlock1545_checked
  · exact ahnhnaColumnBlock1546_checked
  · exact ahnhnaColumnBlock1547_checked
  · exact ahnhnaColumnBlock1548_checked
  · exact ahnhnaColumnBlock1549_checked
  · exact ahnhnaColumnBlock1550_checked
  · exact ahnhnaColumnBlock1551_checked
  · exact ahnhnaColumnBlock1552_checked
  · exact ahnhnaColumnBlock1553_checked
  · exact ahnhnaColumnBlock1554_checked
  · exact ahnhnaColumnBlock1555_checked
  · exact ahnhnaColumnBlock1556_checked
  · exact ahnhnaColumnBlock1557_checked
  · exact ahnhnaColumnBlock1558_checked
  · exact ahnhnaColumnBlock1559_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
