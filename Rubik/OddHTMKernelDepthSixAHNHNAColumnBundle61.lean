module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart610
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart611
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart612
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart613
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart614
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart615
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart616
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart617
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart618
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart619
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle61 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2440, ahnhnaColumnBlock2441, ahnhnaColumnBlock2442, ahnhnaColumnBlock2443,
  ahnhnaColumnBlock2444, ahnhnaColumnBlock2445, ahnhnaColumnBlock2446, ahnhnaColumnBlock2447,
  ahnhnaColumnBlock2448, ahnhnaColumnBlock2449, ahnhnaColumnBlock2450, ahnhnaColumnBlock2451,
  ahnhnaColumnBlock2452, ahnhnaColumnBlock2453, ahnhnaColumnBlock2454, ahnhnaColumnBlock2455,
  ahnhnaColumnBlock2456, ahnhnaColumnBlock2457, ahnhnaColumnBlock2458, ahnhnaColumnBlock2459,
  ahnhnaColumnBlock2460, ahnhnaColumnBlock2461, ahnhnaColumnBlock2462, ahnhnaColumnBlock2463,
  ahnhnaColumnBlock2464, ahnhnaColumnBlock2465, ahnhnaColumnBlock2466, ahnhnaColumnBlock2467,
  ahnhnaColumnBlock2468, ahnhnaColumnBlock2469, ahnhnaColumnBlock2470, ahnhnaColumnBlock2471,
  ahnhnaColumnBlock2472, ahnhnaColumnBlock2473, ahnhnaColumnBlock2474, ahnhnaColumnBlock2475,
  ahnhnaColumnBlock2476, ahnhnaColumnBlock2477, ahnhnaColumnBlock2478, ahnhnaColumnBlock2479
], rfl⟩

theorem ahnhnaColumnBundle61_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2440 + i.val)) (ahnhnaColumnBundle61.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2440_checked
  · exact ahnhnaColumnBlock2441_checked
  · exact ahnhnaColumnBlock2442_checked
  · exact ahnhnaColumnBlock2443_checked
  · exact ahnhnaColumnBlock2444_checked
  · exact ahnhnaColumnBlock2445_checked
  · exact ahnhnaColumnBlock2446_checked
  · exact ahnhnaColumnBlock2447_checked
  · exact ahnhnaColumnBlock2448_checked
  · exact ahnhnaColumnBlock2449_checked
  · exact ahnhnaColumnBlock2450_checked
  · exact ahnhnaColumnBlock2451_checked
  · exact ahnhnaColumnBlock2452_checked
  · exact ahnhnaColumnBlock2453_checked
  · exact ahnhnaColumnBlock2454_checked
  · exact ahnhnaColumnBlock2455_checked
  · exact ahnhnaColumnBlock2456_checked
  · exact ahnhnaColumnBlock2457_checked
  · exact ahnhnaColumnBlock2458_checked
  · exact ahnhnaColumnBlock2459_checked
  · exact ahnhnaColumnBlock2460_checked
  · exact ahnhnaColumnBlock2461_checked
  · exact ahnhnaColumnBlock2462_checked
  · exact ahnhnaColumnBlock2463_checked
  · exact ahnhnaColumnBlock2464_checked
  · exact ahnhnaColumnBlock2465_checked
  · exact ahnhnaColumnBlock2466_checked
  · exact ahnhnaColumnBlock2467_checked
  · exact ahnhnaColumnBlock2468_checked
  · exact ahnhnaColumnBlock2469_checked
  · exact ahnhnaColumnBlock2470_checked
  · exact ahnhnaColumnBlock2471_checked
  · exact ahnhnaColumnBlock2472_checked
  · exact ahnhnaColumnBlock2473_checked
  · exact ahnhnaColumnBlock2474_checked
  · exact ahnhnaColumnBlock2475_checked
  · exact ahnhnaColumnBlock2476_checked
  · exact ahnhnaColumnBlock2477_checked
  · exact ahnhnaColumnBlock2478_checked
  · exact ahnhnaColumnBlock2479_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
