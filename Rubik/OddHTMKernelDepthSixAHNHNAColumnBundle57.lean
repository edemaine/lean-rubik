module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart570
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart571
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart572
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart573
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart574
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart575
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart576
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart577
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart578
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart579
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle57 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2280, ahnhnaColumnBlock2281, ahnhnaColumnBlock2282, ahnhnaColumnBlock2283,
  ahnhnaColumnBlock2284, ahnhnaColumnBlock2285, ahnhnaColumnBlock2286, ahnhnaColumnBlock2287,
  ahnhnaColumnBlock2288, ahnhnaColumnBlock2289, ahnhnaColumnBlock2290, ahnhnaColumnBlock2291,
  ahnhnaColumnBlock2292, ahnhnaColumnBlock2293, ahnhnaColumnBlock2294, ahnhnaColumnBlock2295,
  ahnhnaColumnBlock2296, ahnhnaColumnBlock2297, ahnhnaColumnBlock2298, ahnhnaColumnBlock2299,
  ahnhnaColumnBlock2300, ahnhnaColumnBlock2301, ahnhnaColumnBlock2302, ahnhnaColumnBlock2303,
  ahnhnaColumnBlock2304, ahnhnaColumnBlock2305, ahnhnaColumnBlock2306, ahnhnaColumnBlock2307,
  ahnhnaColumnBlock2308, ahnhnaColumnBlock2309, ahnhnaColumnBlock2310, ahnhnaColumnBlock2311,
  ahnhnaColumnBlock2312, ahnhnaColumnBlock2313, ahnhnaColumnBlock2314, ahnhnaColumnBlock2315,
  ahnhnaColumnBlock2316, ahnhnaColumnBlock2317, ahnhnaColumnBlock2318, ahnhnaColumnBlock2319
], rfl⟩

theorem ahnhnaColumnBundle57_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2280 + i.val)) (ahnhnaColumnBundle57.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2280_checked
  · exact ahnhnaColumnBlock2281_checked
  · exact ahnhnaColumnBlock2282_checked
  · exact ahnhnaColumnBlock2283_checked
  · exact ahnhnaColumnBlock2284_checked
  · exact ahnhnaColumnBlock2285_checked
  · exact ahnhnaColumnBlock2286_checked
  · exact ahnhnaColumnBlock2287_checked
  · exact ahnhnaColumnBlock2288_checked
  · exact ahnhnaColumnBlock2289_checked
  · exact ahnhnaColumnBlock2290_checked
  · exact ahnhnaColumnBlock2291_checked
  · exact ahnhnaColumnBlock2292_checked
  · exact ahnhnaColumnBlock2293_checked
  · exact ahnhnaColumnBlock2294_checked
  · exact ahnhnaColumnBlock2295_checked
  · exact ahnhnaColumnBlock2296_checked
  · exact ahnhnaColumnBlock2297_checked
  · exact ahnhnaColumnBlock2298_checked
  · exact ahnhnaColumnBlock2299_checked
  · exact ahnhnaColumnBlock2300_checked
  · exact ahnhnaColumnBlock2301_checked
  · exact ahnhnaColumnBlock2302_checked
  · exact ahnhnaColumnBlock2303_checked
  · exact ahnhnaColumnBlock2304_checked
  · exact ahnhnaColumnBlock2305_checked
  · exact ahnhnaColumnBlock2306_checked
  · exact ahnhnaColumnBlock2307_checked
  · exact ahnhnaColumnBlock2308_checked
  · exact ahnhnaColumnBlock2309_checked
  · exact ahnhnaColumnBlock2310_checked
  · exact ahnhnaColumnBlock2311_checked
  · exact ahnhnaColumnBlock2312_checked
  · exact ahnhnaColumnBlock2313_checked
  · exact ahnhnaColumnBlock2314_checked
  · exact ahnhnaColumnBlock2315_checked
  · exact ahnhnaColumnBlock2316_checked
  · exact ahnhnaColumnBlock2317_checked
  · exact ahnhnaColumnBlock2318_checked
  · exact ahnhnaColumnBlock2319_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
