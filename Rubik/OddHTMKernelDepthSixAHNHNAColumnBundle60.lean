module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart600
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart601
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart602
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart603
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart604
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart605
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart606
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart607
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart608
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart609
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle60 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2400, ahnhnaColumnBlock2401, ahnhnaColumnBlock2402, ahnhnaColumnBlock2403,
  ahnhnaColumnBlock2404, ahnhnaColumnBlock2405, ahnhnaColumnBlock2406, ahnhnaColumnBlock2407,
  ahnhnaColumnBlock2408, ahnhnaColumnBlock2409, ahnhnaColumnBlock2410, ahnhnaColumnBlock2411,
  ahnhnaColumnBlock2412, ahnhnaColumnBlock2413, ahnhnaColumnBlock2414, ahnhnaColumnBlock2415,
  ahnhnaColumnBlock2416, ahnhnaColumnBlock2417, ahnhnaColumnBlock2418, ahnhnaColumnBlock2419,
  ahnhnaColumnBlock2420, ahnhnaColumnBlock2421, ahnhnaColumnBlock2422, ahnhnaColumnBlock2423,
  ahnhnaColumnBlock2424, ahnhnaColumnBlock2425, ahnhnaColumnBlock2426, ahnhnaColumnBlock2427,
  ahnhnaColumnBlock2428, ahnhnaColumnBlock2429, ahnhnaColumnBlock2430, ahnhnaColumnBlock2431,
  ahnhnaColumnBlock2432, ahnhnaColumnBlock2433, ahnhnaColumnBlock2434, ahnhnaColumnBlock2435,
  ahnhnaColumnBlock2436, ahnhnaColumnBlock2437, ahnhnaColumnBlock2438, ahnhnaColumnBlock2439
], rfl⟩

theorem ahnhnaColumnBundle60_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2400 + i.val)) (ahnhnaColumnBundle60.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2400_checked
  · exact ahnhnaColumnBlock2401_checked
  · exact ahnhnaColumnBlock2402_checked
  · exact ahnhnaColumnBlock2403_checked
  · exact ahnhnaColumnBlock2404_checked
  · exact ahnhnaColumnBlock2405_checked
  · exact ahnhnaColumnBlock2406_checked
  · exact ahnhnaColumnBlock2407_checked
  · exact ahnhnaColumnBlock2408_checked
  · exact ahnhnaColumnBlock2409_checked
  · exact ahnhnaColumnBlock2410_checked
  · exact ahnhnaColumnBlock2411_checked
  · exact ahnhnaColumnBlock2412_checked
  · exact ahnhnaColumnBlock2413_checked
  · exact ahnhnaColumnBlock2414_checked
  · exact ahnhnaColumnBlock2415_checked
  · exact ahnhnaColumnBlock2416_checked
  · exact ahnhnaColumnBlock2417_checked
  · exact ahnhnaColumnBlock2418_checked
  · exact ahnhnaColumnBlock2419_checked
  · exact ahnhnaColumnBlock2420_checked
  · exact ahnhnaColumnBlock2421_checked
  · exact ahnhnaColumnBlock2422_checked
  · exact ahnhnaColumnBlock2423_checked
  · exact ahnhnaColumnBlock2424_checked
  · exact ahnhnaColumnBlock2425_checked
  · exact ahnhnaColumnBlock2426_checked
  · exact ahnhnaColumnBlock2427_checked
  · exact ahnhnaColumnBlock2428_checked
  · exact ahnhnaColumnBlock2429_checked
  · exact ahnhnaColumnBlock2430_checked
  · exact ahnhnaColumnBlock2431_checked
  · exact ahnhnaColumnBlock2432_checked
  · exact ahnhnaColumnBlock2433_checked
  · exact ahnhnaColumnBlock2434_checked
  · exact ahnhnaColumnBlock2435_checked
  · exact ahnhnaColumnBlock2436_checked
  · exact ahnhnaColumnBlock2437_checked
  · exact ahnhnaColumnBlock2438_checked
  · exact ahnhnaColumnBlock2439_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
