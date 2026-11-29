module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart420
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart421
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart422
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart423
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart424
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart425
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart426
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart427
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart428
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart429
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle42 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1680, ahnhnaColumnBlock1681, ahnhnaColumnBlock1682, ahnhnaColumnBlock1683,
  ahnhnaColumnBlock1684, ahnhnaColumnBlock1685, ahnhnaColumnBlock1686, ahnhnaColumnBlock1687,
  ahnhnaColumnBlock1688, ahnhnaColumnBlock1689, ahnhnaColumnBlock1690, ahnhnaColumnBlock1691,
  ahnhnaColumnBlock1692, ahnhnaColumnBlock1693, ahnhnaColumnBlock1694, ahnhnaColumnBlock1695,
  ahnhnaColumnBlock1696, ahnhnaColumnBlock1697, ahnhnaColumnBlock1698, ahnhnaColumnBlock1699,
  ahnhnaColumnBlock1700, ahnhnaColumnBlock1701, ahnhnaColumnBlock1702, ahnhnaColumnBlock1703,
  ahnhnaColumnBlock1704, ahnhnaColumnBlock1705, ahnhnaColumnBlock1706, ahnhnaColumnBlock1707,
  ahnhnaColumnBlock1708, ahnhnaColumnBlock1709, ahnhnaColumnBlock1710, ahnhnaColumnBlock1711,
  ahnhnaColumnBlock1712, ahnhnaColumnBlock1713, ahnhnaColumnBlock1714, ahnhnaColumnBlock1715,
  ahnhnaColumnBlock1716, ahnhnaColumnBlock1717, ahnhnaColumnBlock1718, ahnhnaColumnBlock1719
], rfl⟩

theorem ahnhnaColumnBundle42_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1680 + i.val)) (ahnhnaColumnBundle42.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1680_checked
  · exact ahnhnaColumnBlock1681_checked
  · exact ahnhnaColumnBlock1682_checked
  · exact ahnhnaColumnBlock1683_checked
  · exact ahnhnaColumnBlock1684_checked
  · exact ahnhnaColumnBlock1685_checked
  · exact ahnhnaColumnBlock1686_checked
  · exact ahnhnaColumnBlock1687_checked
  · exact ahnhnaColumnBlock1688_checked
  · exact ahnhnaColumnBlock1689_checked
  · exact ahnhnaColumnBlock1690_checked
  · exact ahnhnaColumnBlock1691_checked
  · exact ahnhnaColumnBlock1692_checked
  · exact ahnhnaColumnBlock1693_checked
  · exact ahnhnaColumnBlock1694_checked
  · exact ahnhnaColumnBlock1695_checked
  · exact ahnhnaColumnBlock1696_checked
  · exact ahnhnaColumnBlock1697_checked
  · exact ahnhnaColumnBlock1698_checked
  · exact ahnhnaColumnBlock1699_checked
  · exact ahnhnaColumnBlock1700_checked
  · exact ahnhnaColumnBlock1701_checked
  · exact ahnhnaColumnBlock1702_checked
  · exact ahnhnaColumnBlock1703_checked
  · exact ahnhnaColumnBlock1704_checked
  · exact ahnhnaColumnBlock1705_checked
  · exact ahnhnaColumnBlock1706_checked
  · exact ahnhnaColumnBlock1707_checked
  · exact ahnhnaColumnBlock1708_checked
  · exact ahnhnaColumnBlock1709_checked
  · exact ahnhnaColumnBlock1710_checked
  · exact ahnhnaColumnBlock1711_checked
  · exact ahnhnaColumnBlock1712_checked
  · exact ahnhnaColumnBlock1713_checked
  · exact ahnhnaColumnBlock1714_checked
  · exact ahnhnaColumnBlock1715_checked
  · exact ahnhnaColumnBlock1716_checked
  · exact ahnhnaColumnBlock1717_checked
  · exact ahnhnaColumnBlock1718_checked
  · exact ahnhnaColumnBlock1719_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
