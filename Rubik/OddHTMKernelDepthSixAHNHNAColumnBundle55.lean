module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart550
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart551
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart552
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart553
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart554
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart555
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart556
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart557
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart558
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart559
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle55 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2200, ahnhnaColumnBlock2201, ahnhnaColumnBlock2202, ahnhnaColumnBlock2203,
  ahnhnaColumnBlock2204, ahnhnaColumnBlock2205, ahnhnaColumnBlock2206, ahnhnaColumnBlock2207,
  ahnhnaColumnBlock2208, ahnhnaColumnBlock2209, ahnhnaColumnBlock2210, ahnhnaColumnBlock2211,
  ahnhnaColumnBlock2212, ahnhnaColumnBlock2213, ahnhnaColumnBlock2214, ahnhnaColumnBlock2215,
  ahnhnaColumnBlock2216, ahnhnaColumnBlock2217, ahnhnaColumnBlock2218, ahnhnaColumnBlock2219,
  ahnhnaColumnBlock2220, ahnhnaColumnBlock2221, ahnhnaColumnBlock2222, ahnhnaColumnBlock2223,
  ahnhnaColumnBlock2224, ahnhnaColumnBlock2225, ahnhnaColumnBlock2226, ahnhnaColumnBlock2227,
  ahnhnaColumnBlock2228, ahnhnaColumnBlock2229, ahnhnaColumnBlock2230, ahnhnaColumnBlock2231,
  ahnhnaColumnBlock2232, ahnhnaColumnBlock2233, ahnhnaColumnBlock2234, ahnhnaColumnBlock2235,
  ahnhnaColumnBlock2236, ahnhnaColumnBlock2237, ahnhnaColumnBlock2238, ahnhnaColumnBlock2239
], rfl⟩

theorem ahnhnaColumnBundle55_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2200 + i.val)) (ahnhnaColumnBundle55.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2200_checked
  · exact ahnhnaColumnBlock2201_checked
  · exact ahnhnaColumnBlock2202_checked
  · exact ahnhnaColumnBlock2203_checked
  · exact ahnhnaColumnBlock2204_checked
  · exact ahnhnaColumnBlock2205_checked
  · exact ahnhnaColumnBlock2206_checked
  · exact ahnhnaColumnBlock2207_checked
  · exact ahnhnaColumnBlock2208_checked
  · exact ahnhnaColumnBlock2209_checked
  · exact ahnhnaColumnBlock2210_checked
  · exact ahnhnaColumnBlock2211_checked
  · exact ahnhnaColumnBlock2212_checked
  · exact ahnhnaColumnBlock2213_checked
  · exact ahnhnaColumnBlock2214_checked
  · exact ahnhnaColumnBlock2215_checked
  · exact ahnhnaColumnBlock2216_checked
  · exact ahnhnaColumnBlock2217_checked
  · exact ahnhnaColumnBlock2218_checked
  · exact ahnhnaColumnBlock2219_checked
  · exact ahnhnaColumnBlock2220_checked
  · exact ahnhnaColumnBlock2221_checked
  · exact ahnhnaColumnBlock2222_checked
  · exact ahnhnaColumnBlock2223_checked
  · exact ahnhnaColumnBlock2224_checked
  · exact ahnhnaColumnBlock2225_checked
  · exact ahnhnaColumnBlock2226_checked
  · exact ahnhnaColumnBlock2227_checked
  · exact ahnhnaColumnBlock2228_checked
  · exact ahnhnaColumnBlock2229_checked
  · exact ahnhnaColumnBlock2230_checked
  · exact ahnhnaColumnBlock2231_checked
  · exact ahnhnaColumnBlock2232_checked
  · exact ahnhnaColumnBlock2233_checked
  · exact ahnhnaColumnBlock2234_checked
  · exact ahnhnaColumnBlock2235_checked
  · exact ahnhnaColumnBlock2236_checked
  · exact ahnhnaColumnBlock2237_checked
  · exact ahnhnaColumnBlock2238_checked
  · exact ahnhnaColumnBlock2239_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
