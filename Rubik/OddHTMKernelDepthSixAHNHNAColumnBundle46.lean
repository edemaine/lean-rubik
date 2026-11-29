module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart460
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart461
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart462
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart463
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart464
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart465
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart466
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart467
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart468
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart469
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle46 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1840, ahnhnaColumnBlock1841, ahnhnaColumnBlock1842, ahnhnaColumnBlock1843,
  ahnhnaColumnBlock1844, ahnhnaColumnBlock1845, ahnhnaColumnBlock1846, ahnhnaColumnBlock1847,
  ahnhnaColumnBlock1848, ahnhnaColumnBlock1849, ahnhnaColumnBlock1850, ahnhnaColumnBlock1851,
  ahnhnaColumnBlock1852, ahnhnaColumnBlock1853, ahnhnaColumnBlock1854, ahnhnaColumnBlock1855,
  ahnhnaColumnBlock1856, ahnhnaColumnBlock1857, ahnhnaColumnBlock1858, ahnhnaColumnBlock1859,
  ahnhnaColumnBlock1860, ahnhnaColumnBlock1861, ahnhnaColumnBlock1862, ahnhnaColumnBlock1863,
  ahnhnaColumnBlock1864, ahnhnaColumnBlock1865, ahnhnaColumnBlock1866, ahnhnaColumnBlock1867,
  ahnhnaColumnBlock1868, ahnhnaColumnBlock1869, ahnhnaColumnBlock1870, ahnhnaColumnBlock1871,
  ahnhnaColumnBlock1872, ahnhnaColumnBlock1873, ahnhnaColumnBlock1874, ahnhnaColumnBlock1875,
  ahnhnaColumnBlock1876, ahnhnaColumnBlock1877, ahnhnaColumnBlock1878, ahnhnaColumnBlock1879
], rfl⟩

theorem ahnhnaColumnBundle46_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1840 + i.val)) (ahnhnaColumnBundle46.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1840_checked
  · exact ahnhnaColumnBlock1841_checked
  · exact ahnhnaColumnBlock1842_checked
  · exact ahnhnaColumnBlock1843_checked
  · exact ahnhnaColumnBlock1844_checked
  · exact ahnhnaColumnBlock1845_checked
  · exact ahnhnaColumnBlock1846_checked
  · exact ahnhnaColumnBlock1847_checked
  · exact ahnhnaColumnBlock1848_checked
  · exact ahnhnaColumnBlock1849_checked
  · exact ahnhnaColumnBlock1850_checked
  · exact ahnhnaColumnBlock1851_checked
  · exact ahnhnaColumnBlock1852_checked
  · exact ahnhnaColumnBlock1853_checked
  · exact ahnhnaColumnBlock1854_checked
  · exact ahnhnaColumnBlock1855_checked
  · exact ahnhnaColumnBlock1856_checked
  · exact ahnhnaColumnBlock1857_checked
  · exact ahnhnaColumnBlock1858_checked
  · exact ahnhnaColumnBlock1859_checked
  · exact ahnhnaColumnBlock1860_checked
  · exact ahnhnaColumnBlock1861_checked
  · exact ahnhnaColumnBlock1862_checked
  · exact ahnhnaColumnBlock1863_checked
  · exact ahnhnaColumnBlock1864_checked
  · exact ahnhnaColumnBlock1865_checked
  · exact ahnhnaColumnBlock1866_checked
  · exact ahnhnaColumnBlock1867_checked
  · exact ahnhnaColumnBlock1868_checked
  · exact ahnhnaColumnBlock1869_checked
  · exact ahnhnaColumnBlock1870_checked
  · exact ahnhnaColumnBlock1871_checked
  · exact ahnhnaColumnBlock1872_checked
  · exact ahnhnaColumnBlock1873_checked
  · exact ahnhnaColumnBlock1874_checked
  · exact ahnhnaColumnBlock1875_checked
  · exact ahnhnaColumnBlock1876_checked
  · exact ahnhnaColumnBlock1877_checked
  · exact ahnhnaColumnBlock1878_checked
  · exact ahnhnaColumnBlock1879_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
