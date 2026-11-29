module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_52 : List RawMixedReplayRow := [
  ⟨⟨1409, 0, []⟩, ⟨1409, #v[0, 0, ((Nat.shiftLeft 1 31199)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 53)), ((Nat.shiftLeft 1 35930)), 0, 0, 0, 0], [⟨(some 3), 4337, 13, false, 69⟩, ⟨(some 8), 802, 0, false, 802⟩], 0x208000000000000000000000000000000000000000000004000000⟩, 0⟩,
  ⟨⟨1410, 0, []⟩, ⟨1410, #v[0, 0, ((Nat.shiftLeft 1 34110)), 0, ((Nat.shiftLeft 1 2537)), 0, ((Nat.shiftLeft 1 21569)), 0, 0, ((Nat.shiftLeft 1 27253)), 0, ((Nat.shiftLeft 1 27253)), ((Nat.shiftLeft 1 21569) ||| (Nat.shiftLeft 1 22102) ||| (Nat.shiftLeft 1 27253)), ((Nat.shiftLeft 1 9778)), 0, ((Nat.shiftLeft 1 22102) ||| (Nat.shiftLeft 1 40188)), 0, ((Nat.shiftLeft 1 21569) ||| (Nat.shiftLeft 1 27253) ||| (Nat.shiftLeft 1 34110)), ((Nat.shiftLeft 1 21569) ||| (Nat.shiftLeft 1 27253)), ((Nat.shiftLeft 1 38444)), ((Nat.shiftLeft 1 9778)), 0, 0, ((Nat.shiftLeft 1 40188))], [⟨(some 0), 1010, 0, false, 1010⟩, ⟨(some 4), 2005, 3, true, 955⟩, ⟨(some 5), 21556, 10, true, 5362⟩, ⟨(some 8), 812, 0, true, 788⟩, ⟨(some 9), 33072, 12, false, 2810⟩], 0x4000004000401013000080400200420040000200000000800002000080000000⟩, 0⟩,
  ⟨⟨1411, 0, []⟩, ⟨1411, #v[((Nat.shiftLeft 1 35163)), ((Nat.shiftLeft 1 17488)), 0, 0, ((Nat.shiftLeft 1 31318)), 0, ((Nat.shiftLeft 1 30822)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12203)), 0, ((Nat.shiftLeft 1 17488) ||| (Nat.shiftLeft 1 22463)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37649)), 0], [⟨(some 2), 3828, 3, true, 1945⟩, ⟨(some 4), 2004, 9, false, 1520⟩, ⟨(some 6), 26593, 4, false, 2595⟩, ⟨(some 7), 6439, 8, false, 5385⟩, ⟨(some 8), 813, 0, true, 785⟩], 0x400000000000000000030000100000000000000000000800002000000004008⟩, 0⟩,
  ⟨⟨1412, 0, []⟩, ⟨1412, #v[0, ((Nat.shiftLeft 1 2665) ||| (Nat.shiftLeft 1 25662)), ((Nat.shiftLeft 1 2665) ||| (Nat.shiftLeft 1 25662)), 0, ((Nat.shiftLeft 1 2665) ||| (Nat.shiftLeft 1 9824) ||| (Nat.shiftLeft 1 34643)), 0, ((Nat.shiftLeft 1 2665) ||| (Nat.shiftLeft 1 36176)), 0, 0, ((Nat.shiftLeft 1 9824)), 0, (decodePositions 8 0x13ab42354044830643e04cc0086b40f2681ad5), ((Nat.shiftLeft 1 33241)), 0, 0, (decodePositions 5 0x8fa10c87c189381a7f00a69), 0, ((Nat.shiftLeft 1 2665) ||| (Nat.shiftLeft 1 9824) ||| (Nat.shiftLeft 1 25662)), (decodePositions 5 0x9d5a0c87c099800f2680a69), 0, 0, (decodePositions 4 0x11aa0190f810d680a69), 0, ((Nat.shiftLeft 1 13566) ||| (Nat.shiftLeft 1 25662))], [⟨(some 0), 1008, 9, true, 290⟩, ⟨(some 1), 15812, 11, false, 1412⟩, ⟨(some 8), 810, 0, false, 810⟩, ⟨(some 9), 33074, 1, false, 17930⟩], 0x4001030000010180300080400000200c0c000020000000180000600000801000⟩, 0⟩,
  ⟨⟨1413, 0, []⟩, ⟨1413, #v[0, 0, 0, ((Nat.shiftLeft 1 6109) ||| (Nat.shiftLeft 1 9214) ||| (Nat.shiftLeft 1 28820)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28813) ||| (Nat.shiftLeft 1 33848)), 0], [⟨(some 4), 2008, 0, false, 2008⟩, ⟨(some 5), 21554, 4, false, 5372⟩, ⟨(some 8), 811, 0, false, 811⟩], 0x10000000000000000000000000000000000000000000000000004c000000000⟩, 0⟩,
  ⟨⟨1415, 0, []⟩, ⟨1415, #v[((Nat.shiftLeft 1 13729)), ((Nat.shiftLeft 1 38354)), ((Nat.shiftLeft 1 28208)), ((Nat.shiftLeft 1 13729)), 0, 0, ((Nat.shiftLeft 1 31614)), 0, ((Nat.shiftLeft 1 28221)), ((Nat.shiftLeft 1 20611) ||| (Nat.shiftLeft 1 38354)), 0, ((Nat.shiftLeft 1 24412) ||| (Nat.shiftLeft 1 38703)), ((Nat.shiftLeft 1 30701)), 0, 0, (decodePositions 4 0x1247e248dc11288032d), 0, (decodePositions 5 0x9a0912e5e248dc42cf810a8), ((Nat.shiftLeft 1 23837) ||| (Nat.shiftLeft 1 31614) ||| (Nat.shiftLeft 1 38703)), 0, 0, 0, 0, 0], [⟨(some 0), 1012, 10, true, 963⟩, ⟨(some 1), 15815, 11, false, 1401⟩, ⟨(some 8), 814, 0, true, 802⟩, ⟨(some 9), 33077, 15, true, 7856⟩], 0x18090100040800000002404000030040010000000000801002004⟩, 0⟩,
  ⟨⟨1423, 0, []⟩, ⟨1423, #v[0, 0, ((Nat.shiftLeft 1 32605)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3028)), 0, ((Nat.shiftLeft 1 3316) ||| (Nat.shiftLeft 1 12032) ||| (Nat.shiftLeft 1 36818)), ((Nat.shiftLeft 1 37165)), 0, 0, ((Nat.shiftLeft 1 3316)), 0, ((Nat.shiftLeft 1 3833) ||| (Nat.shiftLeft 1 21674))], [⟨(some 2), 3798, 6, false, 1950⟩, ⟨(some 7), 6413, 4, true, 2711⟩], 0x200000040000004008400001000000000000000000000000000000000002000000⟩, 0⟩,
  ⟨⟨1424, 0, []⟩, ⟨1424, #v[0, ((Nat.shiftLeft 1 310) ||| (Nat.shiftLeft 1 28907)), 0, ((Nat.shiftLeft 1 13810)), ((Nat.shiftLeft 1 310) ||| (Nat.shiftLeft 1 4252)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13810)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3750) ||| (Nat.shiftLeft 1 34344) ||| (Nat.shiftLeft 1 38894)), ((Nat.shiftLeft 1 194) ||| (Nat.shiftLeft 1 13810)), 0, 0, ((Nat.shiftLeft 1 194) ||| (Nat.shiftLeft 1 13810)), 0, ((Nat.shiftLeft 1 310)), ((Nat.shiftLeft 1 13810)), 0], [⟨(some 2), 3803, 10, true, 2079⟩, ⟨(some 4), 1928, 6, false, 1814⟩, ⟨(some 5), 21524, 10, false, 7867⟩, ⟨(some 7), 6411, 4, true, 1031⟩], 0x80100000500000014008000000000000100000000000000002004000020000⟩, 0⟩
]

private theorem mhnbReplayRows12_52_checked : mhnbReplayRows12_52.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_52_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_52 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_52_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
