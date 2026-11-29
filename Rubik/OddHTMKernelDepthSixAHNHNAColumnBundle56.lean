module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart560
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart561
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart562
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart563
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart564
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart565
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart566
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart567
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart568
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart569
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle56 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2240, ahnhnaColumnBlock2241, ahnhnaColumnBlock2242, ahnhnaColumnBlock2243,
  ahnhnaColumnBlock2244, ahnhnaColumnBlock2245, ahnhnaColumnBlock2246, ahnhnaColumnBlock2247,
  ahnhnaColumnBlock2248, ahnhnaColumnBlock2249, ahnhnaColumnBlock2250, ahnhnaColumnBlock2251,
  ahnhnaColumnBlock2252, ahnhnaColumnBlock2253, ahnhnaColumnBlock2254, ahnhnaColumnBlock2255,
  ahnhnaColumnBlock2256, ahnhnaColumnBlock2257, ahnhnaColumnBlock2258, ahnhnaColumnBlock2259,
  ahnhnaColumnBlock2260, ahnhnaColumnBlock2261, ahnhnaColumnBlock2262, ahnhnaColumnBlock2263,
  ahnhnaColumnBlock2264, ahnhnaColumnBlock2265, ahnhnaColumnBlock2266, ahnhnaColumnBlock2267,
  ahnhnaColumnBlock2268, ahnhnaColumnBlock2269, ahnhnaColumnBlock2270, ahnhnaColumnBlock2271,
  ahnhnaColumnBlock2272, ahnhnaColumnBlock2273, ahnhnaColumnBlock2274, ahnhnaColumnBlock2275,
  ahnhnaColumnBlock2276, ahnhnaColumnBlock2277, ahnhnaColumnBlock2278, ahnhnaColumnBlock2279
], rfl⟩

theorem ahnhnaColumnBundle56_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2240 + i.val)) (ahnhnaColumnBundle56.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2240_checked
  · exact ahnhnaColumnBlock2241_checked
  · exact ahnhnaColumnBlock2242_checked
  · exact ahnhnaColumnBlock2243_checked
  · exact ahnhnaColumnBlock2244_checked
  · exact ahnhnaColumnBlock2245_checked
  · exact ahnhnaColumnBlock2246_checked
  · exact ahnhnaColumnBlock2247_checked
  · exact ahnhnaColumnBlock2248_checked
  · exact ahnhnaColumnBlock2249_checked
  · exact ahnhnaColumnBlock2250_checked
  · exact ahnhnaColumnBlock2251_checked
  · exact ahnhnaColumnBlock2252_checked
  · exact ahnhnaColumnBlock2253_checked
  · exact ahnhnaColumnBlock2254_checked
  · exact ahnhnaColumnBlock2255_checked
  · exact ahnhnaColumnBlock2256_checked
  · exact ahnhnaColumnBlock2257_checked
  · exact ahnhnaColumnBlock2258_checked
  · exact ahnhnaColumnBlock2259_checked
  · exact ahnhnaColumnBlock2260_checked
  · exact ahnhnaColumnBlock2261_checked
  · exact ahnhnaColumnBlock2262_checked
  · exact ahnhnaColumnBlock2263_checked
  · exact ahnhnaColumnBlock2264_checked
  · exact ahnhnaColumnBlock2265_checked
  · exact ahnhnaColumnBlock2266_checked
  · exact ahnhnaColumnBlock2267_checked
  · exact ahnhnaColumnBlock2268_checked
  · exact ahnhnaColumnBlock2269_checked
  · exact ahnhnaColumnBlock2270_checked
  · exact ahnhnaColumnBlock2271_checked
  · exact ahnhnaColumnBlock2272_checked
  · exact ahnhnaColumnBlock2273_checked
  · exact ahnhnaColumnBlock2274_checked
  · exact ahnhnaColumnBlock2275_checked
  · exact ahnhnaColumnBlock2276_checked
  · exact ahnhnaColumnBlock2277_checked
  · exact ahnhnaColumnBlock2278_checked
  · exact ahnhnaColumnBlock2279_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
