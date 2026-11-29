module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart580
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart581
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart582
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart583
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart584
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart585
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart586
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart587
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart588
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart589
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle58 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2320, ahnhnaColumnBlock2321, ahnhnaColumnBlock2322, ahnhnaColumnBlock2323,
  ahnhnaColumnBlock2324, ahnhnaColumnBlock2325, ahnhnaColumnBlock2326, ahnhnaColumnBlock2327,
  ahnhnaColumnBlock2328, ahnhnaColumnBlock2329, ahnhnaColumnBlock2330, ahnhnaColumnBlock2331,
  ahnhnaColumnBlock2332, ahnhnaColumnBlock2333, ahnhnaColumnBlock2334, ahnhnaColumnBlock2335,
  ahnhnaColumnBlock2336, ahnhnaColumnBlock2337, ahnhnaColumnBlock2338, ahnhnaColumnBlock2339,
  ahnhnaColumnBlock2340, ahnhnaColumnBlock2341, ahnhnaColumnBlock2342, ahnhnaColumnBlock2343,
  ahnhnaColumnBlock2344, ahnhnaColumnBlock2345, ahnhnaColumnBlock2346, ahnhnaColumnBlock2347,
  ahnhnaColumnBlock2348, ahnhnaColumnBlock2349, ahnhnaColumnBlock2350, ahnhnaColumnBlock2351,
  ahnhnaColumnBlock2352, ahnhnaColumnBlock2353, ahnhnaColumnBlock2354, ahnhnaColumnBlock2355,
  ahnhnaColumnBlock2356, ahnhnaColumnBlock2357, ahnhnaColumnBlock2358, ahnhnaColumnBlock2359
], rfl⟩

theorem ahnhnaColumnBundle58_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2320 + i.val)) (ahnhnaColumnBundle58.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2320_checked
  · exact ahnhnaColumnBlock2321_checked
  · exact ahnhnaColumnBlock2322_checked
  · exact ahnhnaColumnBlock2323_checked
  · exact ahnhnaColumnBlock2324_checked
  · exact ahnhnaColumnBlock2325_checked
  · exact ahnhnaColumnBlock2326_checked
  · exact ahnhnaColumnBlock2327_checked
  · exact ahnhnaColumnBlock2328_checked
  · exact ahnhnaColumnBlock2329_checked
  · exact ahnhnaColumnBlock2330_checked
  · exact ahnhnaColumnBlock2331_checked
  · exact ahnhnaColumnBlock2332_checked
  · exact ahnhnaColumnBlock2333_checked
  · exact ahnhnaColumnBlock2334_checked
  · exact ahnhnaColumnBlock2335_checked
  · exact ahnhnaColumnBlock2336_checked
  · exact ahnhnaColumnBlock2337_checked
  · exact ahnhnaColumnBlock2338_checked
  · exact ahnhnaColumnBlock2339_checked
  · exact ahnhnaColumnBlock2340_checked
  · exact ahnhnaColumnBlock2341_checked
  · exact ahnhnaColumnBlock2342_checked
  · exact ahnhnaColumnBlock2343_checked
  · exact ahnhnaColumnBlock2344_checked
  · exact ahnhnaColumnBlock2345_checked
  · exact ahnhnaColumnBlock2346_checked
  · exact ahnhnaColumnBlock2347_checked
  · exact ahnhnaColumnBlock2348_checked
  · exact ahnhnaColumnBlock2349_checked
  · exact ahnhnaColumnBlock2350_checked
  · exact ahnhnaColumnBlock2351_checked
  · exact ahnhnaColumnBlock2352_checked
  · exact ahnhnaColumnBlock2353_checked
  · exact ahnhnaColumnBlock2354_checked
  · exact ahnhnaColumnBlock2355_checked
  · exact ahnhnaColumnBlock2356_checked
  · exact ahnhnaColumnBlock2357_checked
  · exact ahnhnaColumnBlock2358_checked
  · exact ahnhnaColumnBlock2359_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
