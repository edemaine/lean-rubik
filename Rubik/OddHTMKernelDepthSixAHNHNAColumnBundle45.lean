module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart450
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart451
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart452
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart453
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart454
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart455
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart456
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart457
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart458
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart459
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle45 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1800, ahnhnaColumnBlock1801, ahnhnaColumnBlock1802, ahnhnaColumnBlock1803,
  ahnhnaColumnBlock1804, ahnhnaColumnBlock1805, ahnhnaColumnBlock1806, ahnhnaColumnBlock1807,
  ahnhnaColumnBlock1808, ahnhnaColumnBlock1809, ahnhnaColumnBlock1810, ahnhnaColumnBlock1811,
  ahnhnaColumnBlock1812, ahnhnaColumnBlock1813, ahnhnaColumnBlock1814, ahnhnaColumnBlock1815,
  ahnhnaColumnBlock1816, ahnhnaColumnBlock1817, ahnhnaColumnBlock1818, ahnhnaColumnBlock1819,
  ahnhnaColumnBlock1820, ahnhnaColumnBlock1821, ahnhnaColumnBlock1822, ahnhnaColumnBlock1823,
  ahnhnaColumnBlock1824, ahnhnaColumnBlock1825, ahnhnaColumnBlock1826, ahnhnaColumnBlock1827,
  ahnhnaColumnBlock1828, ahnhnaColumnBlock1829, ahnhnaColumnBlock1830, ahnhnaColumnBlock1831,
  ahnhnaColumnBlock1832, ahnhnaColumnBlock1833, ahnhnaColumnBlock1834, ahnhnaColumnBlock1835,
  ahnhnaColumnBlock1836, ahnhnaColumnBlock1837, ahnhnaColumnBlock1838, ahnhnaColumnBlock1839
], rfl⟩

theorem ahnhnaColumnBundle45_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1800 + i.val)) (ahnhnaColumnBundle45.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1800_checked
  · exact ahnhnaColumnBlock1801_checked
  · exact ahnhnaColumnBlock1802_checked
  · exact ahnhnaColumnBlock1803_checked
  · exact ahnhnaColumnBlock1804_checked
  · exact ahnhnaColumnBlock1805_checked
  · exact ahnhnaColumnBlock1806_checked
  · exact ahnhnaColumnBlock1807_checked
  · exact ahnhnaColumnBlock1808_checked
  · exact ahnhnaColumnBlock1809_checked
  · exact ahnhnaColumnBlock1810_checked
  · exact ahnhnaColumnBlock1811_checked
  · exact ahnhnaColumnBlock1812_checked
  · exact ahnhnaColumnBlock1813_checked
  · exact ahnhnaColumnBlock1814_checked
  · exact ahnhnaColumnBlock1815_checked
  · exact ahnhnaColumnBlock1816_checked
  · exact ahnhnaColumnBlock1817_checked
  · exact ahnhnaColumnBlock1818_checked
  · exact ahnhnaColumnBlock1819_checked
  · exact ahnhnaColumnBlock1820_checked
  · exact ahnhnaColumnBlock1821_checked
  · exact ahnhnaColumnBlock1822_checked
  · exact ahnhnaColumnBlock1823_checked
  · exact ahnhnaColumnBlock1824_checked
  · exact ahnhnaColumnBlock1825_checked
  · exact ahnhnaColumnBlock1826_checked
  · exact ahnhnaColumnBlock1827_checked
  · exact ahnhnaColumnBlock1828_checked
  · exact ahnhnaColumnBlock1829_checked
  · exact ahnhnaColumnBlock1830_checked
  · exact ahnhnaColumnBlock1831_checked
  · exact ahnhnaColumnBlock1832_checked
  · exact ahnhnaColumnBlock1833_checked
  · exact ahnhnaColumnBlock1834_checked
  · exact ahnhnaColumnBlock1835_checked
  · exact ahnhnaColumnBlock1836_checked
  · exact ahnhnaColumnBlock1837_checked
  · exact ahnhnaColumnBlock1838_checked
  · exact ahnhnaColumnBlock1839_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
