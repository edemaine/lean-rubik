module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart410
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart411
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart412
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart413
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart414
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart415
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart416
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart417
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart418
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart419
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle41 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1640, ahnhnaColumnBlock1641, ahnhnaColumnBlock1642, ahnhnaColumnBlock1643,
  ahnhnaColumnBlock1644, ahnhnaColumnBlock1645, ahnhnaColumnBlock1646, ahnhnaColumnBlock1647,
  ahnhnaColumnBlock1648, ahnhnaColumnBlock1649, ahnhnaColumnBlock1650, ahnhnaColumnBlock1651,
  ahnhnaColumnBlock1652, ahnhnaColumnBlock1653, ahnhnaColumnBlock1654, ahnhnaColumnBlock1655,
  ahnhnaColumnBlock1656, ahnhnaColumnBlock1657, ahnhnaColumnBlock1658, ahnhnaColumnBlock1659,
  ahnhnaColumnBlock1660, ahnhnaColumnBlock1661, ahnhnaColumnBlock1662, ahnhnaColumnBlock1663,
  ahnhnaColumnBlock1664, ahnhnaColumnBlock1665, ahnhnaColumnBlock1666, ahnhnaColumnBlock1667,
  ahnhnaColumnBlock1668, ahnhnaColumnBlock1669, ahnhnaColumnBlock1670, ahnhnaColumnBlock1671,
  ahnhnaColumnBlock1672, ahnhnaColumnBlock1673, ahnhnaColumnBlock1674, ahnhnaColumnBlock1675,
  ahnhnaColumnBlock1676, ahnhnaColumnBlock1677, ahnhnaColumnBlock1678, ahnhnaColumnBlock1679
], rfl⟩

theorem ahnhnaColumnBundle41_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1640 + i.val)) (ahnhnaColumnBundle41.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1640_checked
  · exact ahnhnaColumnBlock1641_checked
  · exact ahnhnaColumnBlock1642_checked
  · exact ahnhnaColumnBlock1643_checked
  · exact ahnhnaColumnBlock1644_checked
  · exact ahnhnaColumnBlock1645_checked
  · exact ahnhnaColumnBlock1646_checked
  · exact ahnhnaColumnBlock1647_checked
  · exact ahnhnaColumnBlock1648_checked
  · exact ahnhnaColumnBlock1649_checked
  · exact ahnhnaColumnBlock1650_checked
  · exact ahnhnaColumnBlock1651_checked
  · exact ahnhnaColumnBlock1652_checked
  · exact ahnhnaColumnBlock1653_checked
  · exact ahnhnaColumnBlock1654_checked
  · exact ahnhnaColumnBlock1655_checked
  · exact ahnhnaColumnBlock1656_checked
  · exact ahnhnaColumnBlock1657_checked
  · exact ahnhnaColumnBlock1658_checked
  · exact ahnhnaColumnBlock1659_checked
  · exact ahnhnaColumnBlock1660_checked
  · exact ahnhnaColumnBlock1661_checked
  · exact ahnhnaColumnBlock1662_checked
  · exact ahnhnaColumnBlock1663_checked
  · exact ahnhnaColumnBlock1664_checked
  · exact ahnhnaColumnBlock1665_checked
  · exact ahnhnaColumnBlock1666_checked
  · exact ahnhnaColumnBlock1667_checked
  · exact ahnhnaColumnBlock1668_checked
  · exact ahnhnaColumnBlock1669_checked
  · exact ahnhnaColumnBlock1670_checked
  · exact ahnhnaColumnBlock1671_checked
  · exact ahnhnaColumnBlock1672_checked
  · exact ahnhnaColumnBlock1673_checked
  · exact ahnhnaColumnBlock1674_checked
  · exact ahnhnaColumnBlock1675_checked
  · exact ahnhnaColumnBlock1676_checked
  · exact ahnhnaColumnBlock1677_checked
  · exact ahnhnaColumnBlock1678_checked
  · exact ahnhnaColumnBlock1679_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
