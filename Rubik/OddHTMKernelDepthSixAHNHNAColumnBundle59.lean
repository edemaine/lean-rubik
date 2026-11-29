module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart590
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart591
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart592
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart593
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart594
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart595
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart596
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart597
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart598
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart599
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle59 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2360, ahnhnaColumnBlock2361, ahnhnaColumnBlock2362, ahnhnaColumnBlock2363,
  ahnhnaColumnBlock2364, ahnhnaColumnBlock2365, ahnhnaColumnBlock2366, ahnhnaColumnBlock2367,
  ahnhnaColumnBlock2368, ahnhnaColumnBlock2369, ahnhnaColumnBlock2370, ahnhnaColumnBlock2371,
  ahnhnaColumnBlock2372, ahnhnaColumnBlock2373, ahnhnaColumnBlock2374, ahnhnaColumnBlock2375,
  ahnhnaColumnBlock2376, ahnhnaColumnBlock2377, ahnhnaColumnBlock2378, ahnhnaColumnBlock2379,
  ahnhnaColumnBlock2380, ahnhnaColumnBlock2381, ahnhnaColumnBlock2382, ahnhnaColumnBlock2383,
  ahnhnaColumnBlock2384, ahnhnaColumnBlock2385, ahnhnaColumnBlock2386, ahnhnaColumnBlock2387,
  ahnhnaColumnBlock2388, ahnhnaColumnBlock2389, ahnhnaColumnBlock2390, ahnhnaColumnBlock2391,
  ahnhnaColumnBlock2392, ahnhnaColumnBlock2393, ahnhnaColumnBlock2394, ahnhnaColumnBlock2395,
  ahnhnaColumnBlock2396, ahnhnaColumnBlock2397, ahnhnaColumnBlock2398, ahnhnaColumnBlock2399
], rfl⟩

theorem ahnhnaColumnBundle59_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2360 + i.val)) (ahnhnaColumnBundle59.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2360_checked
  · exact ahnhnaColumnBlock2361_checked
  · exact ahnhnaColumnBlock2362_checked
  · exact ahnhnaColumnBlock2363_checked
  · exact ahnhnaColumnBlock2364_checked
  · exact ahnhnaColumnBlock2365_checked
  · exact ahnhnaColumnBlock2366_checked
  · exact ahnhnaColumnBlock2367_checked
  · exact ahnhnaColumnBlock2368_checked
  · exact ahnhnaColumnBlock2369_checked
  · exact ahnhnaColumnBlock2370_checked
  · exact ahnhnaColumnBlock2371_checked
  · exact ahnhnaColumnBlock2372_checked
  · exact ahnhnaColumnBlock2373_checked
  · exact ahnhnaColumnBlock2374_checked
  · exact ahnhnaColumnBlock2375_checked
  · exact ahnhnaColumnBlock2376_checked
  · exact ahnhnaColumnBlock2377_checked
  · exact ahnhnaColumnBlock2378_checked
  · exact ahnhnaColumnBlock2379_checked
  · exact ahnhnaColumnBlock2380_checked
  · exact ahnhnaColumnBlock2381_checked
  · exact ahnhnaColumnBlock2382_checked
  · exact ahnhnaColumnBlock2383_checked
  · exact ahnhnaColumnBlock2384_checked
  · exact ahnhnaColumnBlock2385_checked
  · exact ahnhnaColumnBlock2386_checked
  · exact ahnhnaColumnBlock2387_checked
  · exact ahnhnaColumnBlock2388_checked
  · exact ahnhnaColumnBlock2389_checked
  · exact ahnhnaColumnBlock2390_checked
  · exact ahnhnaColumnBlock2391_checked
  · exact ahnhnaColumnBlock2392_checked
  · exact ahnhnaColumnBlock2393_checked
  · exact ahnhnaColumnBlock2394_checked
  · exact ahnhnaColumnBlock2395_checked
  · exact ahnhnaColumnBlock2396_checked
  · exact ahnhnaColumnBlock2397_checked
  · exact ahnhnaColumnBlock2398_checked
  · exact ahnhnaColumnBlock2399_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
