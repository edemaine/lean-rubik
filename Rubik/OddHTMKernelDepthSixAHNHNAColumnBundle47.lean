module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart470
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart471
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart472
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart473
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart474
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart475
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart476
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart477
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart478
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart479
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle47 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1880, ahnhnaColumnBlock1881, ahnhnaColumnBlock1882, ahnhnaColumnBlock1883,
  ahnhnaColumnBlock1884, ahnhnaColumnBlock1885, ahnhnaColumnBlock1886, ahnhnaColumnBlock1887,
  ahnhnaColumnBlock1888, ahnhnaColumnBlock1889, ahnhnaColumnBlock1890, ahnhnaColumnBlock1891,
  ahnhnaColumnBlock1892, ahnhnaColumnBlock1893, ahnhnaColumnBlock1894, ahnhnaColumnBlock1895,
  ahnhnaColumnBlock1896, ahnhnaColumnBlock1897, ahnhnaColumnBlock1898, ahnhnaColumnBlock1899,
  ahnhnaColumnBlock1900, ahnhnaColumnBlock1901, ahnhnaColumnBlock1902, ahnhnaColumnBlock1903,
  ahnhnaColumnBlock1904, ahnhnaColumnBlock1905, ahnhnaColumnBlock1906, ahnhnaColumnBlock1907,
  ahnhnaColumnBlock1908, ahnhnaColumnBlock1909, ahnhnaColumnBlock1910, ahnhnaColumnBlock1911,
  ahnhnaColumnBlock1912, ahnhnaColumnBlock1913, ahnhnaColumnBlock1914, ahnhnaColumnBlock1915,
  ahnhnaColumnBlock1916, ahnhnaColumnBlock1917, ahnhnaColumnBlock1918, ahnhnaColumnBlock1919
], rfl⟩

theorem ahnhnaColumnBundle47_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1880 + i.val)) (ahnhnaColumnBundle47.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1880_checked
  · exact ahnhnaColumnBlock1881_checked
  · exact ahnhnaColumnBlock1882_checked
  · exact ahnhnaColumnBlock1883_checked
  · exact ahnhnaColumnBlock1884_checked
  · exact ahnhnaColumnBlock1885_checked
  · exact ahnhnaColumnBlock1886_checked
  · exact ahnhnaColumnBlock1887_checked
  · exact ahnhnaColumnBlock1888_checked
  · exact ahnhnaColumnBlock1889_checked
  · exact ahnhnaColumnBlock1890_checked
  · exact ahnhnaColumnBlock1891_checked
  · exact ahnhnaColumnBlock1892_checked
  · exact ahnhnaColumnBlock1893_checked
  · exact ahnhnaColumnBlock1894_checked
  · exact ahnhnaColumnBlock1895_checked
  · exact ahnhnaColumnBlock1896_checked
  · exact ahnhnaColumnBlock1897_checked
  · exact ahnhnaColumnBlock1898_checked
  · exact ahnhnaColumnBlock1899_checked
  · exact ahnhnaColumnBlock1900_checked
  · exact ahnhnaColumnBlock1901_checked
  · exact ahnhnaColumnBlock1902_checked
  · exact ahnhnaColumnBlock1903_checked
  · exact ahnhnaColumnBlock1904_checked
  · exact ahnhnaColumnBlock1905_checked
  · exact ahnhnaColumnBlock1906_checked
  · exact ahnhnaColumnBlock1907_checked
  · exact ahnhnaColumnBlock1908_checked
  · exact ahnhnaColumnBlock1909_checked
  · exact ahnhnaColumnBlock1910_checked
  · exact ahnhnaColumnBlock1911_checked
  · exact ahnhnaColumnBlock1912_checked
  · exact ahnhnaColumnBlock1913_checked
  · exact ahnhnaColumnBlock1914_checked
  · exact ahnhnaColumnBlock1915_checked
  · exact ahnhnaColumnBlock1916_checked
  · exact ahnhnaColumnBlock1917_checked
  · exact ahnhnaColumnBlock1918_checked
  · exact ahnhnaColumnBlock1919_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
