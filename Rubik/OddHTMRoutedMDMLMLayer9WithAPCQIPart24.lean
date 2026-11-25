module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_24 : List RawMixedReplayRow := [
  ⟨⟨5189, 0, []⟩,
    ⟨5189, rawLanesWithFallback 5189 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14271)), 0, ((Nat.shiftLeft 1 12579) ||| (Nat.shiftLeft 1 22369)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5564, 11, false, 5516⟩, ⟨(some 8), 39995, 9, false, 7737⟩, ⟨(some 9), 8765, 8, true, 1135⟩], 0x600000040000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5217, 0, []⟩,
    ⟨5217, rawLanesWithFallback 5217 0 #v[0, ((Nat.shiftLeft 1 7465) ||| (Nat.shiftLeft 1 11763)), ((Nat.shiftLeft 1 3491) ||| (Nat.shiftLeft 1 6127) ||| (Nat.shiftLeft 1 36390)), ((Nat.shiftLeft 1 21307)), ((Nat.shiftLeft 1 21161)), ((Nat.shiftLeft 1 2809)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12519)), ((Nat.shiftLeft 1 12237) ||| (Nat.shiftLeft 1 12649) ||| (Nat.shiftLeft 1 18953)), 0, ((Nat.shiftLeft 1 21307)), (decodePositions 8 0xc26417e282f3b8551d08bba0bf34179c81791), 0, ((Nat.shiftLeft 1 11763)), 0, (decodePositions 6 0x4a040669806bac0c0fc119881a58), 0, ((Nat.shiftLeft 1 1217) ||| (Nat.shiftLeft 1 32809) ||| (Nat.shiftLeft 1 32847)), 0, ((Nat.shiftLeft 1 12014) ||| (Nat.shiftLeft 1 20938))], [⟨(some 0), 5244, 9, false, 1495⟩, ⟨(some 1), 11577, 9, true, 6040⟩, ⟨(some 2), 5105, 7, true, 1978⟩, ⟨(some 3), 5586, 11, false, 5378⟩, ⟨(some 4), 5698, 5, false, 1111⟩, ⟨(some 5), 2307, 10, false, 1312⟩, ⟨(some 6), 23187, 10, false, 6346⟩, ⟨(some 7), 25347, 11, false, 2587⟩, ⟨(some 8), 39969, 1, false, 3767⟩, ⟨(some 9), 8811, 8, false, 2361⟩], 0x81000103000f8000100000c344000040a040000000000000000802002012980000⟩,
    0⟩,
  ⟨⟨5242, 0, []⟩,
    ⟨5242, rawLanesWithFallback 5242 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27395)), 0, 0, 0, 0, 0], [⟨(some 8), 40049, 7, true, 7737⟩], 0x8000000000000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5254, 0, []⟩,
    ⟨5254, rawLanesWithFallback 5254 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20595)), 0, 0, ((Nat.shiftLeft 1 20595)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 8853, 13, false, 5921⟩], 0x4000000020000000000000000⟩,
    0⟩,
  ⟨⟨5255, 0, []⟩,
    ⟨5255, rawLanesWithFallback 5255 0 #v[0, 0, ((Nat.shiftLeft 1 21615)), 0, 0, ((Nat.shiftLeft 1 8777) ||| (Nat.shiftLeft 1 32655)), ((Nat.shiftLeft 1 2008)), 0, 0, ((Nat.shiftLeft 1 3509)), 0, ((Nat.shiftLeft 1 8195) ||| (Nat.shiftLeft 1 17556)), ((Nat.shiftLeft 1 3509) ||| (Nat.shiftLeft 1 12529)), ((Nat.shiftLeft 1 17263) ||| (Nat.shiftLeft 1 20887)), 0, ((Nat.shiftLeft 1 13225) ||| (Nat.shiftLeft 1 22739) ||| (Nat.shiftLeft 1 23747)), 0, ((Nat.shiftLeft 1 17555)), (decodePositions 5 0x58d3089280cea4187880db5), ((Nat.shiftLeft 1 17544) ||| (Nat.shiftLeft 1 18424)), 0, 0, 0, (decodePositions 4 0xb9861634c277d81f18)], [⟨(some 0), 5212, 5, true, 1495⟩, ⟨(some 1), 11615, 3, false, 6040⟩, ⟨(some 3), 5534, 6, true, 344⟩, ⟨(some 6), 23251, 12, true, 5385⟩, ⟨(some 8), 40054, 3, false, 7882⟩, ⟨(some 9), 8852, 13, false, 5924⟩], 0x10c00000000808218020000280000201200c002000000008010100000001000000⟩,
    0⟩,
  ⟨⟨5337, 0, []⟩,
    ⟨5337, rawLanesWithFallback 5337 0 #v[0, ((Nat.shiftLeft 1 33395)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5307)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 23427, 9, true, 6356⟩, ⟨(some 8), 39849, 1, true, 2577⟩], 0x100000000000000000000000000100000⟩,
    0⟩,
  ⟨⟨5349, 0, []⟩,
    ⟨5349, rawLanesWithFallback 5349 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16376)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16376)), 0], [⟨(some 9), 8709, 7, false, 1991⟩], 0x1000000000000000000000000000000000000004000000000000000000000000⟩,
    0⟩,
  ⟨⟨5356, 0, []⟩,
    ⟨5356, rawLanesWithFallback 5356 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33275)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39917, 6, false, 7436⟩], 0x200000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨5359, 0, []⟩,
    ⟨5359, rawLanesWithFallback 5359 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32963)), ((Nat.shiftLeft 1 33401)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33401)), 0, 0, 0, ((Nat.shiftLeft 1 32957)), 0, 0, 0, 0, 0], [⟨(some 2), 5385, 0, false, 5385⟩, ⟨(some 7), 25633, 11, true, 1945⟩], 0x4000000000002000000000000000082000000000000000000000⟩,
    0⟩,
  ⟨⟨5361, 0, []⟩,
    ⟨5361, rawLanesWithFallback 5361 0 #v[((Nat.shiftLeft 1 28064)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21868)), 0, 0, 0, ((Nat.shiftLeft 1 28064)), 0, 0, 0, 0], [⟨(some 2), 5383, 0, false, 5383⟩, ⟨(some 6), 23475, 10, false, 5385⟩], 0x100000000010000000000000000000000000000000000000000008⟩,
    0⟩,
  ⟨⟨5368, 0, []⟩,
    ⟨5368, rawLanesWithFallback 5368 0 #v[0, 0, ((Nat.shiftLeft 1 29731)), ((Nat.shiftLeft 1 32825)), 0, 0, 0, ((Nat.shiftLeft 1 21321)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5695, 11, false, 5359⟩, ⟨(some 2), 5380, 14, true, 824⟩, ⟨(some 8), 39923, 14, false, 6273⟩], 0x100000000040000800000⟩,
    0⟩,
  ⟨⟨5372, 0, []⟩,
    ⟨5372, rawLanesWithFallback 5372 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17548)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5321, 11, false, 5225⟩], 0x10000000000000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows9_24_checked : apcqiReplayRows9_24.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_24_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_24 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_24_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
