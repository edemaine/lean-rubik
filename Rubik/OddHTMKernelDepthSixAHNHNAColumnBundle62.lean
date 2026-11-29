module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart620
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart621
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart622
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart623
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart624
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart625
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart626
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart627
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart628
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart629
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle62 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2480, ahnhnaColumnBlock2481, ahnhnaColumnBlock2482, ahnhnaColumnBlock2483,
  ahnhnaColumnBlock2484, ahnhnaColumnBlock2485, ahnhnaColumnBlock2486, ahnhnaColumnBlock2487,
  ahnhnaColumnBlock2488, ahnhnaColumnBlock2489, ahnhnaColumnBlock2490, ahnhnaColumnBlock2491,
  ahnhnaColumnBlock2492, ahnhnaColumnBlock2493, ahnhnaColumnBlock2494, ahnhnaColumnBlock2495,
  ahnhnaColumnBlock2496, ahnhnaColumnBlock2497, ahnhnaColumnBlock2498, ahnhnaColumnBlock2499,
  ahnhnaColumnBlock2500, ahnhnaColumnBlock2501, ahnhnaColumnBlock2502, ahnhnaColumnBlock2503,
  ahnhnaColumnBlock2504, ahnhnaColumnBlock2505, ahnhnaColumnBlock2506, ahnhnaColumnBlock2507,
  ahnhnaColumnBlock2508, ahnhnaColumnBlock2509, ahnhnaColumnBlock2510, ahnhnaColumnBlock2511,
  ahnhnaColumnBlock2512, ahnhnaColumnBlock2513, ahnhnaColumnBlock2514, ahnhnaColumnBlock2515,
  ahnhnaColumnBlock2516, ahnhnaColumnBlock2517, ahnhnaColumnBlock2518, ahnhnaColumnBlock2519
], rfl⟩

theorem ahnhnaColumnBundle62_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2480 + i.val)) (ahnhnaColumnBundle62.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2480_checked
  · exact ahnhnaColumnBlock2481_checked
  · exact ahnhnaColumnBlock2482_checked
  · exact ahnhnaColumnBlock2483_checked
  · exact ahnhnaColumnBlock2484_checked
  · exact ahnhnaColumnBlock2485_checked
  · exact ahnhnaColumnBlock2486_checked
  · exact ahnhnaColumnBlock2487_checked
  · exact ahnhnaColumnBlock2488_checked
  · exact ahnhnaColumnBlock2489_checked
  · exact ahnhnaColumnBlock2490_checked
  · exact ahnhnaColumnBlock2491_checked
  · exact ahnhnaColumnBlock2492_checked
  · exact ahnhnaColumnBlock2493_checked
  · exact ahnhnaColumnBlock2494_checked
  · exact ahnhnaColumnBlock2495_checked
  · exact ahnhnaColumnBlock2496_checked
  · exact ahnhnaColumnBlock2497_checked
  · exact ahnhnaColumnBlock2498_checked
  · exact ahnhnaColumnBlock2499_checked
  · exact ahnhnaColumnBlock2500_checked
  · exact ahnhnaColumnBlock2501_checked
  · exact ahnhnaColumnBlock2502_checked
  · exact ahnhnaColumnBlock2503_checked
  · exact ahnhnaColumnBlock2504_checked
  · exact ahnhnaColumnBlock2505_checked
  · exact ahnhnaColumnBlock2506_checked
  · exact ahnhnaColumnBlock2507_checked
  · exact ahnhnaColumnBlock2508_checked
  · exact ahnhnaColumnBlock2509_checked
  · exact ahnhnaColumnBlock2510_checked
  · exact ahnhnaColumnBlock2511_checked
  · exact ahnhnaColumnBlock2512_checked
  · exact ahnhnaColumnBlock2513_checked
  · exact ahnhnaColumnBlock2514_checked
  · exact ahnhnaColumnBlock2515_checked
  · exact ahnhnaColumnBlock2516_checked
  · exact ahnhnaColumnBlock2517_checked
  · exact ahnhnaColumnBlock2518_checked
  · exact ahnhnaColumnBlock2519_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
