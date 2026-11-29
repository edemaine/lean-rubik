module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart540
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart541
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart542
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart543
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart544
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart545
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart546
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart547
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart548
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart549
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle54 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2160, ahnhnaColumnBlock2161, ahnhnaColumnBlock2162, ahnhnaColumnBlock2163,
  ahnhnaColumnBlock2164, ahnhnaColumnBlock2165, ahnhnaColumnBlock2166, ahnhnaColumnBlock2167,
  ahnhnaColumnBlock2168, ahnhnaColumnBlock2169, ahnhnaColumnBlock2170, ahnhnaColumnBlock2171,
  ahnhnaColumnBlock2172, ahnhnaColumnBlock2173, ahnhnaColumnBlock2174, ahnhnaColumnBlock2175,
  ahnhnaColumnBlock2176, ahnhnaColumnBlock2177, ahnhnaColumnBlock2178, ahnhnaColumnBlock2179,
  ahnhnaColumnBlock2180, ahnhnaColumnBlock2181, ahnhnaColumnBlock2182, ahnhnaColumnBlock2183,
  ahnhnaColumnBlock2184, ahnhnaColumnBlock2185, ahnhnaColumnBlock2186, ahnhnaColumnBlock2187,
  ahnhnaColumnBlock2188, ahnhnaColumnBlock2189, ahnhnaColumnBlock2190, ahnhnaColumnBlock2191,
  ahnhnaColumnBlock2192, ahnhnaColumnBlock2193, ahnhnaColumnBlock2194, ahnhnaColumnBlock2195,
  ahnhnaColumnBlock2196, ahnhnaColumnBlock2197, ahnhnaColumnBlock2198, ahnhnaColumnBlock2199
], rfl⟩

theorem ahnhnaColumnBundle54_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2160 + i.val)) (ahnhnaColumnBundle54.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2160_checked
  · exact ahnhnaColumnBlock2161_checked
  · exact ahnhnaColumnBlock2162_checked
  · exact ahnhnaColumnBlock2163_checked
  · exact ahnhnaColumnBlock2164_checked
  · exact ahnhnaColumnBlock2165_checked
  · exact ahnhnaColumnBlock2166_checked
  · exact ahnhnaColumnBlock2167_checked
  · exact ahnhnaColumnBlock2168_checked
  · exact ahnhnaColumnBlock2169_checked
  · exact ahnhnaColumnBlock2170_checked
  · exact ahnhnaColumnBlock2171_checked
  · exact ahnhnaColumnBlock2172_checked
  · exact ahnhnaColumnBlock2173_checked
  · exact ahnhnaColumnBlock2174_checked
  · exact ahnhnaColumnBlock2175_checked
  · exact ahnhnaColumnBlock2176_checked
  · exact ahnhnaColumnBlock2177_checked
  · exact ahnhnaColumnBlock2178_checked
  · exact ahnhnaColumnBlock2179_checked
  · exact ahnhnaColumnBlock2180_checked
  · exact ahnhnaColumnBlock2181_checked
  · exact ahnhnaColumnBlock2182_checked
  · exact ahnhnaColumnBlock2183_checked
  · exact ahnhnaColumnBlock2184_checked
  · exact ahnhnaColumnBlock2185_checked
  · exact ahnhnaColumnBlock2186_checked
  · exact ahnhnaColumnBlock2187_checked
  · exact ahnhnaColumnBlock2188_checked
  · exact ahnhnaColumnBlock2189_checked
  · exact ahnhnaColumnBlock2190_checked
  · exact ahnhnaColumnBlock2191_checked
  · exact ahnhnaColumnBlock2192_checked
  · exact ahnhnaColumnBlock2193_checked
  · exact ahnhnaColumnBlock2194_checked
  · exact ahnhnaColumnBlock2195_checked
  · exact ahnhnaColumnBlock2196_checked
  · exact ahnhnaColumnBlock2197_checked
  · exact ahnhnaColumnBlock2198_checked
  · exact ahnhnaColumnBlock2199_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
