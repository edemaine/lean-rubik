module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart510
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart511
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart512
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart513
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart514
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart515
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart516
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart517
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart518
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart519
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle51 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2040, ahnhnaColumnBlock2041, ahnhnaColumnBlock2042, ahnhnaColumnBlock2043,
  ahnhnaColumnBlock2044, ahnhnaColumnBlock2045, ahnhnaColumnBlock2046, ahnhnaColumnBlock2047,
  ahnhnaColumnBlock2048, ahnhnaColumnBlock2049, ahnhnaColumnBlock2050, ahnhnaColumnBlock2051,
  ahnhnaColumnBlock2052, ahnhnaColumnBlock2053, ahnhnaColumnBlock2054, ahnhnaColumnBlock2055,
  ahnhnaColumnBlock2056, ahnhnaColumnBlock2057, ahnhnaColumnBlock2058, ahnhnaColumnBlock2059,
  ahnhnaColumnBlock2060, ahnhnaColumnBlock2061, ahnhnaColumnBlock2062, ahnhnaColumnBlock2063,
  ahnhnaColumnBlock2064, ahnhnaColumnBlock2065, ahnhnaColumnBlock2066, ahnhnaColumnBlock2067,
  ahnhnaColumnBlock2068, ahnhnaColumnBlock2069, ahnhnaColumnBlock2070, ahnhnaColumnBlock2071,
  ahnhnaColumnBlock2072, ahnhnaColumnBlock2073, ahnhnaColumnBlock2074, ahnhnaColumnBlock2075,
  ahnhnaColumnBlock2076, ahnhnaColumnBlock2077, ahnhnaColumnBlock2078, ahnhnaColumnBlock2079
], rfl⟩

theorem ahnhnaColumnBundle51_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2040 + i.val)) (ahnhnaColumnBundle51.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2040_checked
  · exact ahnhnaColumnBlock2041_checked
  · exact ahnhnaColumnBlock2042_checked
  · exact ahnhnaColumnBlock2043_checked
  · exact ahnhnaColumnBlock2044_checked
  · exact ahnhnaColumnBlock2045_checked
  · exact ahnhnaColumnBlock2046_checked
  · exact ahnhnaColumnBlock2047_checked
  · exact ahnhnaColumnBlock2048_checked
  · exact ahnhnaColumnBlock2049_checked
  · exact ahnhnaColumnBlock2050_checked
  · exact ahnhnaColumnBlock2051_checked
  · exact ahnhnaColumnBlock2052_checked
  · exact ahnhnaColumnBlock2053_checked
  · exact ahnhnaColumnBlock2054_checked
  · exact ahnhnaColumnBlock2055_checked
  · exact ahnhnaColumnBlock2056_checked
  · exact ahnhnaColumnBlock2057_checked
  · exact ahnhnaColumnBlock2058_checked
  · exact ahnhnaColumnBlock2059_checked
  · exact ahnhnaColumnBlock2060_checked
  · exact ahnhnaColumnBlock2061_checked
  · exact ahnhnaColumnBlock2062_checked
  · exact ahnhnaColumnBlock2063_checked
  · exact ahnhnaColumnBlock2064_checked
  · exact ahnhnaColumnBlock2065_checked
  · exact ahnhnaColumnBlock2066_checked
  · exact ahnhnaColumnBlock2067_checked
  · exact ahnhnaColumnBlock2068_checked
  · exact ahnhnaColumnBlock2069_checked
  · exact ahnhnaColumnBlock2070_checked
  · exact ahnhnaColumnBlock2071_checked
  · exact ahnhnaColumnBlock2072_checked
  · exact ahnhnaColumnBlock2073_checked
  · exact ahnhnaColumnBlock2074_checked
  · exact ahnhnaColumnBlock2075_checked
  · exact ahnhnaColumnBlock2076_checked
  · exact ahnhnaColumnBlock2077_checked
  · exact ahnhnaColumnBlock2078_checked
  · exact ahnhnaColumnBlock2079_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
