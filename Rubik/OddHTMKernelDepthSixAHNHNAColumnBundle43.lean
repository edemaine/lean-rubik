module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart430
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart431
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart432
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart433
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart434
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart435
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart436
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart437
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart438
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart439
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle43 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1720, ahnhnaColumnBlock1721, ahnhnaColumnBlock1722, ahnhnaColumnBlock1723,
  ahnhnaColumnBlock1724, ahnhnaColumnBlock1725, ahnhnaColumnBlock1726, ahnhnaColumnBlock1727,
  ahnhnaColumnBlock1728, ahnhnaColumnBlock1729, ahnhnaColumnBlock1730, ahnhnaColumnBlock1731,
  ahnhnaColumnBlock1732, ahnhnaColumnBlock1733, ahnhnaColumnBlock1734, ahnhnaColumnBlock1735,
  ahnhnaColumnBlock1736, ahnhnaColumnBlock1737, ahnhnaColumnBlock1738, ahnhnaColumnBlock1739,
  ahnhnaColumnBlock1740, ahnhnaColumnBlock1741, ahnhnaColumnBlock1742, ahnhnaColumnBlock1743,
  ahnhnaColumnBlock1744, ahnhnaColumnBlock1745, ahnhnaColumnBlock1746, ahnhnaColumnBlock1747,
  ahnhnaColumnBlock1748, ahnhnaColumnBlock1749, ahnhnaColumnBlock1750, ahnhnaColumnBlock1751,
  ahnhnaColumnBlock1752, ahnhnaColumnBlock1753, ahnhnaColumnBlock1754, ahnhnaColumnBlock1755,
  ahnhnaColumnBlock1756, ahnhnaColumnBlock1757, ahnhnaColumnBlock1758, ahnhnaColumnBlock1759
], rfl⟩

theorem ahnhnaColumnBundle43_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1720 + i.val)) (ahnhnaColumnBundle43.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1720_checked
  · exact ahnhnaColumnBlock1721_checked
  · exact ahnhnaColumnBlock1722_checked
  · exact ahnhnaColumnBlock1723_checked
  · exact ahnhnaColumnBlock1724_checked
  · exact ahnhnaColumnBlock1725_checked
  · exact ahnhnaColumnBlock1726_checked
  · exact ahnhnaColumnBlock1727_checked
  · exact ahnhnaColumnBlock1728_checked
  · exact ahnhnaColumnBlock1729_checked
  · exact ahnhnaColumnBlock1730_checked
  · exact ahnhnaColumnBlock1731_checked
  · exact ahnhnaColumnBlock1732_checked
  · exact ahnhnaColumnBlock1733_checked
  · exact ahnhnaColumnBlock1734_checked
  · exact ahnhnaColumnBlock1735_checked
  · exact ahnhnaColumnBlock1736_checked
  · exact ahnhnaColumnBlock1737_checked
  · exact ahnhnaColumnBlock1738_checked
  · exact ahnhnaColumnBlock1739_checked
  · exact ahnhnaColumnBlock1740_checked
  · exact ahnhnaColumnBlock1741_checked
  · exact ahnhnaColumnBlock1742_checked
  · exact ahnhnaColumnBlock1743_checked
  · exact ahnhnaColumnBlock1744_checked
  · exact ahnhnaColumnBlock1745_checked
  · exact ahnhnaColumnBlock1746_checked
  · exact ahnhnaColumnBlock1747_checked
  · exact ahnhnaColumnBlock1748_checked
  · exact ahnhnaColumnBlock1749_checked
  · exact ahnhnaColumnBlock1750_checked
  · exact ahnhnaColumnBlock1751_checked
  · exact ahnhnaColumnBlock1752_checked
  · exact ahnhnaColumnBlock1753_checked
  · exact ahnhnaColumnBlock1754_checked
  · exact ahnhnaColumnBlock1755_checked
  · exact ahnhnaColumnBlock1756_checked
  · exact ahnhnaColumnBlock1757_checked
  · exact ahnhnaColumnBlock1758_checked
  · exact ahnhnaColumnBlock1759_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
