module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart390
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart391
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart392
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart393
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart394
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart395
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart396
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart397
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart398
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart399
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle39 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1560, ahnhnaColumnBlock1561, ahnhnaColumnBlock1562, ahnhnaColumnBlock1563,
  ahnhnaColumnBlock1564, ahnhnaColumnBlock1565, ahnhnaColumnBlock1566, ahnhnaColumnBlock1567,
  ahnhnaColumnBlock1568, ahnhnaColumnBlock1569, ahnhnaColumnBlock1570, ahnhnaColumnBlock1571,
  ahnhnaColumnBlock1572, ahnhnaColumnBlock1573, ahnhnaColumnBlock1574, ahnhnaColumnBlock1575,
  ahnhnaColumnBlock1576, ahnhnaColumnBlock1577, ahnhnaColumnBlock1578, ahnhnaColumnBlock1579,
  ahnhnaColumnBlock1580, ahnhnaColumnBlock1581, ahnhnaColumnBlock1582, ahnhnaColumnBlock1583,
  ahnhnaColumnBlock1584, ahnhnaColumnBlock1585, ahnhnaColumnBlock1586, ahnhnaColumnBlock1587,
  ahnhnaColumnBlock1588, ahnhnaColumnBlock1589, ahnhnaColumnBlock1590, ahnhnaColumnBlock1591,
  ahnhnaColumnBlock1592, ahnhnaColumnBlock1593, ahnhnaColumnBlock1594, ahnhnaColumnBlock1595,
  ahnhnaColumnBlock1596, ahnhnaColumnBlock1597, ahnhnaColumnBlock1598, ahnhnaColumnBlock1599
], rfl⟩

theorem ahnhnaColumnBundle39_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1560 + i.val)) (ahnhnaColumnBundle39.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1560_checked
  · exact ahnhnaColumnBlock1561_checked
  · exact ahnhnaColumnBlock1562_checked
  · exact ahnhnaColumnBlock1563_checked
  · exact ahnhnaColumnBlock1564_checked
  · exact ahnhnaColumnBlock1565_checked
  · exact ahnhnaColumnBlock1566_checked
  · exact ahnhnaColumnBlock1567_checked
  · exact ahnhnaColumnBlock1568_checked
  · exact ahnhnaColumnBlock1569_checked
  · exact ahnhnaColumnBlock1570_checked
  · exact ahnhnaColumnBlock1571_checked
  · exact ahnhnaColumnBlock1572_checked
  · exact ahnhnaColumnBlock1573_checked
  · exact ahnhnaColumnBlock1574_checked
  · exact ahnhnaColumnBlock1575_checked
  · exact ahnhnaColumnBlock1576_checked
  · exact ahnhnaColumnBlock1577_checked
  · exact ahnhnaColumnBlock1578_checked
  · exact ahnhnaColumnBlock1579_checked
  · exact ahnhnaColumnBlock1580_checked
  · exact ahnhnaColumnBlock1581_checked
  · exact ahnhnaColumnBlock1582_checked
  · exact ahnhnaColumnBlock1583_checked
  · exact ahnhnaColumnBlock1584_checked
  · exact ahnhnaColumnBlock1585_checked
  · exact ahnhnaColumnBlock1586_checked
  · exact ahnhnaColumnBlock1587_checked
  · exact ahnhnaColumnBlock1588_checked
  · exact ahnhnaColumnBlock1589_checked
  · exact ahnhnaColumnBlock1590_checked
  · exact ahnhnaColumnBlock1591_checked
  · exact ahnhnaColumnBlock1592_checked
  · exact ahnhnaColumnBlock1593_checked
  · exact ahnhnaColumnBlock1594_checked
  · exact ahnhnaColumnBlock1595_checked
  · exact ahnhnaColumnBlock1596_checked
  · exact ahnhnaColumnBlock1597_checked
  · exact ahnhnaColumnBlock1598_checked
  · exact ahnhnaColumnBlock1599_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
