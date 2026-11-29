module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart520
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart521
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart522
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart523
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart524
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart525
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart526
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart527
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart528
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart529
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle52 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2080, ahnhnaColumnBlock2081, ahnhnaColumnBlock2082, ahnhnaColumnBlock2083,
  ahnhnaColumnBlock2084, ahnhnaColumnBlock2085, ahnhnaColumnBlock2086, ahnhnaColumnBlock2087,
  ahnhnaColumnBlock2088, ahnhnaColumnBlock2089, ahnhnaColumnBlock2090, ahnhnaColumnBlock2091,
  ahnhnaColumnBlock2092, ahnhnaColumnBlock2093, ahnhnaColumnBlock2094, ahnhnaColumnBlock2095,
  ahnhnaColumnBlock2096, ahnhnaColumnBlock2097, ahnhnaColumnBlock2098, ahnhnaColumnBlock2099,
  ahnhnaColumnBlock2100, ahnhnaColumnBlock2101, ahnhnaColumnBlock2102, ahnhnaColumnBlock2103,
  ahnhnaColumnBlock2104, ahnhnaColumnBlock2105, ahnhnaColumnBlock2106, ahnhnaColumnBlock2107,
  ahnhnaColumnBlock2108, ahnhnaColumnBlock2109, ahnhnaColumnBlock2110, ahnhnaColumnBlock2111,
  ahnhnaColumnBlock2112, ahnhnaColumnBlock2113, ahnhnaColumnBlock2114, ahnhnaColumnBlock2115,
  ahnhnaColumnBlock2116, ahnhnaColumnBlock2117, ahnhnaColumnBlock2118, ahnhnaColumnBlock2119
], rfl⟩

theorem ahnhnaColumnBundle52_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2080 + i.val)) (ahnhnaColumnBundle52.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2080_checked
  · exact ahnhnaColumnBlock2081_checked
  · exact ahnhnaColumnBlock2082_checked
  · exact ahnhnaColumnBlock2083_checked
  · exact ahnhnaColumnBlock2084_checked
  · exact ahnhnaColumnBlock2085_checked
  · exact ahnhnaColumnBlock2086_checked
  · exact ahnhnaColumnBlock2087_checked
  · exact ahnhnaColumnBlock2088_checked
  · exact ahnhnaColumnBlock2089_checked
  · exact ahnhnaColumnBlock2090_checked
  · exact ahnhnaColumnBlock2091_checked
  · exact ahnhnaColumnBlock2092_checked
  · exact ahnhnaColumnBlock2093_checked
  · exact ahnhnaColumnBlock2094_checked
  · exact ahnhnaColumnBlock2095_checked
  · exact ahnhnaColumnBlock2096_checked
  · exact ahnhnaColumnBlock2097_checked
  · exact ahnhnaColumnBlock2098_checked
  · exact ahnhnaColumnBlock2099_checked
  · exact ahnhnaColumnBlock2100_checked
  · exact ahnhnaColumnBlock2101_checked
  · exact ahnhnaColumnBlock2102_checked
  · exact ahnhnaColumnBlock2103_checked
  · exact ahnhnaColumnBlock2104_checked
  · exact ahnhnaColumnBlock2105_checked
  · exact ahnhnaColumnBlock2106_checked
  · exact ahnhnaColumnBlock2107_checked
  · exact ahnhnaColumnBlock2108_checked
  · exact ahnhnaColumnBlock2109_checked
  · exact ahnhnaColumnBlock2110_checked
  · exact ahnhnaColumnBlock2111_checked
  · exact ahnhnaColumnBlock2112_checked
  · exact ahnhnaColumnBlock2113_checked
  · exact ahnhnaColumnBlock2114_checked
  · exact ahnhnaColumnBlock2115_checked
  · exact ahnhnaColumnBlock2116_checked
  · exact ahnhnaColumnBlock2117_checked
  · exact ahnhnaColumnBlock2118_checked
  · exact ahnhnaColumnBlock2119_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
