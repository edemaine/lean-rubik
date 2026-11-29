module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart530
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart531
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart532
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart533
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart534
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart535
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart536
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart537
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart538
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart539
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle53 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2120, ahnhnaColumnBlock2121, ahnhnaColumnBlock2122, ahnhnaColumnBlock2123,
  ahnhnaColumnBlock2124, ahnhnaColumnBlock2125, ahnhnaColumnBlock2126, ahnhnaColumnBlock2127,
  ahnhnaColumnBlock2128, ahnhnaColumnBlock2129, ahnhnaColumnBlock2130, ahnhnaColumnBlock2131,
  ahnhnaColumnBlock2132, ahnhnaColumnBlock2133, ahnhnaColumnBlock2134, ahnhnaColumnBlock2135,
  ahnhnaColumnBlock2136, ahnhnaColumnBlock2137, ahnhnaColumnBlock2138, ahnhnaColumnBlock2139,
  ahnhnaColumnBlock2140, ahnhnaColumnBlock2141, ahnhnaColumnBlock2142, ahnhnaColumnBlock2143,
  ahnhnaColumnBlock2144, ahnhnaColumnBlock2145, ahnhnaColumnBlock2146, ahnhnaColumnBlock2147,
  ahnhnaColumnBlock2148, ahnhnaColumnBlock2149, ahnhnaColumnBlock2150, ahnhnaColumnBlock2151,
  ahnhnaColumnBlock2152, ahnhnaColumnBlock2153, ahnhnaColumnBlock2154, ahnhnaColumnBlock2155,
  ahnhnaColumnBlock2156, ahnhnaColumnBlock2157, ahnhnaColumnBlock2158, ahnhnaColumnBlock2159
], rfl⟩

theorem ahnhnaColumnBundle53_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2120 + i.val)) (ahnhnaColumnBundle53.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2120_checked
  · exact ahnhnaColumnBlock2121_checked
  · exact ahnhnaColumnBlock2122_checked
  · exact ahnhnaColumnBlock2123_checked
  · exact ahnhnaColumnBlock2124_checked
  · exact ahnhnaColumnBlock2125_checked
  · exact ahnhnaColumnBlock2126_checked
  · exact ahnhnaColumnBlock2127_checked
  · exact ahnhnaColumnBlock2128_checked
  · exact ahnhnaColumnBlock2129_checked
  · exact ahnhnaColumnBlock2130_checked
  · exact ahnhnaColumnBlock2131_checked
  · exact ahnhnaColumnBlock2132_checked
  · exact ahnhnaColumnBlock2133_checked
  · exact ahnhnaColumnBlock2134_checked
  · exact ahnhnaColumnBlock2135_checked
  · exact ahnhnaColumnBlock2136_checked
  · exact ahnhnaColumnBlock2137_checked
  · exact ahnhnaColumnBlock2138_checked
  · exact ahnhnaColumnBlock2139_checked
  · exact ahnhnaColumnBlock2140_checked
  · exact ahnhnaColumnBlock2141_checked
  · exact ahnhnaColumnBlock2142_checked
  · exact ahnhnaColumnBlock2143_checked
  · exact ahnhnaColumnBlock2144_checked
  · exact ahnhnaColumnBlock2145_checked
  · exact ahnhnaColumnBlock2146_checked
  · exact ahnhnaColumnBlock2147_checked
  · exact ahnhnaColumnBlock2148_checked
  · exact ahnhnaColumnBlock2149_checked
  · exact ahnhnaColumnBlock2150_checked
  · exact ahnhnaColumnBlock2151_checked
  · exact ahnhnaColumnBlock2152_checked
  · exact ahnhnaColumnBlock2153_checked
  · exact ahnhnaColumnBlock2154_checked
  · exact ahnhnaColumnBlock2155_checked
  · exact ahnhnaColumnBlock2156_checked
  · exact ahnhnaColumnBlock2157_checked
  · exact ahnhnaColumnBlock2158_checked
  · exact ahnhnaColumnBlock2159_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
