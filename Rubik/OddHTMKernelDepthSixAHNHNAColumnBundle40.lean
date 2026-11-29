module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart400
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart401
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart402
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart403
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart404
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart405
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart406
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart407
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart408
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart409
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle40 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1600, ahnhnaColumnBlock1601, ahnhnaColumnBlock1602, ahnhnaColumnBlock1603,
  ahnhnaColumnBlock1604, ahnhnaColumnBlock1605, ahnhnaColumnBlock1606, ahnhnaColumnBlock1607,
  ahnhnaColumnBlock1608, ahnhnaColumnBlock1609, ahnhnaColumnBlock1610, ahnhnaColumnBlock1611,
  ahnhnaColumnBlock1612, ahnhnaColumnBlock1613, ahnhnaColumnBlock1614, ahnhnaColumnBlock1615,
  ahnhnaColumnBlock1616, ahnhnaColumnBlock1617, ahnhnaColumnBlock1618, ahnhnaColumnBlock1619,
  ahnhnaColumnBlock1620, ahnhnaColumnBlock1621, ahnhnaColumnBlock1622, ahnhnaColumnBlock1623,
  ahnhnaColumnBlock1624, ahnhnaColumnBlock1625, ahnhnaColumnBlock1626, ahnhnaColumnBlock1627,
  ahnhnaColumnBlock1628, ahnhnaColumnBlock1629, ahnhnaColumnBlock1630, ahnhnaColumnBlock1631,
  ahnhnaColumnBlock1632, ahnhnaColumnBlock1633, ahnhnaColumnBlock1634, ahnhnaColumnBlock1635,
  ahnhnaColumnBlock1636, ahnhnaColumnBlock1637, ahnhnaColumnBlock1638, ahnhnaColumnBlock1639
], rfl⟩

theorem ahnhnaColumnBundle40_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1600 + i.val)) (ahnhnaColumnBundle40.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1600_checked
  · exact ahnhnaColumnBlock1601_checked
  · exact ahnhnaColumnBlock1602_checked
  · exact ahnhnaColumnBlock1603_checked
  · exact ahnhnaColumnBlock1604_checked
  · exact ahnhnaColumnBlock1605_checked
  · exact ahnhnaColumnBlock1606_checked
  · exact ahnhnaColumnBlock1607_checked
  · exact ahnhnaColumnBlock1608_checked
  · exact ahnhnaColumnBlock1609_checked
  · exact ahnhnaColumnBlock1610_checked
  · exact ahnhnaColumnBlock1611_checked
  · exact ahnhnaColumnBlock1612_checked
  · exact ahnhnaColumnBlock1613_checked
  · exact ahnhnaColumnBlock1614_checked
  · exact ahnhnaColumnBlock1615_checked
  · exact ahnhnaColumnBlock1616_checked
  · exact ahnhnaColumnBlock1617_checked
  · exact ahnhnaColumnBlock1618_checked
  · exact ahnhnaColumnBlock1619_checked
  · exact ahnhnaColumnBlock1620_checked
  · exact ahnhnaColumnBlock1621_checked
  · exact ahnhnaColumnBlock1622_checked
  · exact ahnhnaColumnBlock1623_checked
  · exact ahnhnaColumnBlock1624_checked
  · exact ahnhnaColumnBlock1625_checked
  · exact ahnhnaColumnBlock1626_checked
  · exact ahnhnaColumnBlock1627_checked
  · exact ahnhnaColumnBlock1628_checked
  · exact ahnhnaColumnBlock1629_checked
  · exact ahnhnaColumnBlock1630_checked
  · exact ahnhnaColumnBlock1631_checked
  · exact ahnhnaColumnBlock1632_checked
  · exact ahnhnaColumnBlock1633_checked
  · exact ahnhnaColumnBlock1634_checked
  · exact ahnhnaColumnBlock1635_checked
  · exact ahnhnaColumnBlock1636_checked
  · exact ahnhnaColumnBlock1637_checked
  · exact ahnhnaColumnBlock1638_checked
  · exact ahnhnaColumnBlock1639_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
