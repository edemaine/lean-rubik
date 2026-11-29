module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart440
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart441
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart442
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart443
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart444
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart445
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart446
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart447
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart448
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart449
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle44 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1760, ahnhnaColumnBlock1761, ahnhnaColumnBlock1762, ahnhnaColumnBlock1763,
  ahnhnaColumnBlock1764, ahnhnaColumnBlock1765, ahnhnaColumnBlock1766, ahnhnaColumnBlock1767,
  ahnhnaColumnBlock1768, ahnhnaColumnBlock1769, ahnhnaColumnBlock1770, ahnhnaColumnBlock1771,
  ahnhnaColumnBlock1772, ahnhnaColumnBlock1773, ahnhnaColumnBlock1774, ahnhnaColumnBlock1775,
  ahnhnaColumnBlock1776, ahnhnaColumnBlock1777, ahnhnaColumnBlock1778, ahnhnaColumnBlock1779,
  ahnhnaColumnBlock1780, ahnhnaColumnBlock1781, ahnhnaColumnBlock1782, ahnhnaColumnBlock1783,
  ahnhnaColumnBlock1784, ahnhnaColumnBlock1785, ahnhnaColumnBlock1786, ahnhnaColumnBlock1787,
  ahnhnaColumnBlock1788, ahnhnaColumnBlock1789, ahnhnaColumnBlock1790, ahnhnaColumnBlock1791,
  ahnhnaColumnBlock1792, ahnhnaColumnBlock1793, ahnhnaColumnBlock1794, ahnhnaColumnBlock1795,
  ahnhnaColumnBlock1796, ahnhnaColumnBlock1797, ahnhnaColumnBlock1798, ahnhnaColumnBlock1799
], rfl⟩

theorem ahnhnaColumnBundle44_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1760 + i.val)) (ahnhnaColumnBundle44.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1760_checked
  · exact ahnhnaColumnBlock1761_checked
  · exact ahnhnaColumnBlock1762_checked
  · exact ahnhnaColumnBlock1763_checked
  · exact ahnhnaColumnBlock1764_checked
  · exact ahnhnaColumnBlock1765_checked
  · exact ahnhnaColumnBlock1766_checked
  · exact ahnhnaColumnBlock1767_checked
  · exact ahnhnaColumnBlock1768_checked
  · exact ahnhnaColumnBlock1769_checked
  · exact ahnhnaColumnBlock1770_checked
  · exact ahnhnaColumnBlock1771_checked
  · exact ahnhnaColumnBlock1772_checked
  · exact ahnhnaColumnBlock1773_checked
  · exact ahnhnaColumnBlock1774_checked
  · exact ahnhnaColumnBlock1775_checked
  · exact ahnhnaColumnBlock1776_checked
  · exact ahnhnaColumnBlock1777_checked
  · exact ahnhnaColumnBlock1778_checked
  · exact ahnhnaColumnBlock1779_checked
  · exact ahnhnaColumnBlock1780_checked
  · exact ahnhnaColumnBlock1781_checked
  · exact ahnhnaColumnBlock1782_checked
  · exact ahnhnaColumnBlock1783_checked
  · exact ahnhnaColumnBlock1784_checked
  · exact ahnhnaColumnBlock1785_checked
  · exact ahnhnaColumnBlock1786_checked
  · exact ahnhnaColumnBlock1787_checked
  · exact ahnhnaColumnBlock1788_checked
  · exact ahnhnaColumnBlock1789_checked
  · exact ahnhnaColumnBlock1790_checked
  · exact ahnhnaColumnBlock1791_checked
  · exact ahnhnaColumnBlock1792_checked
  · exact ahnhnaColumnBlock1793_checked
  · exact ahnhnaColumnBlock1794_checked
  · exact ahnhnaColumnBlock1795_checked
  · exact ahnhnaColumnBlock1796_checked
  · exact ahnhnaColumnBlock1797_checked
  · exact ahnhnaColumnBlock1798_checked
  · exact ahnhnaColumnBlock1799_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
