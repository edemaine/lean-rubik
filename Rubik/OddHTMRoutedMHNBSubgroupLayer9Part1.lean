module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_1 : List RawMixedReplayRow := [
  ⟨⟨1034, 0, []⟩, ⟨1034, #v[0, 0, ((Nat.shiftLeft 1 4672)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13579)), ((Nat.shiftLeft 1 3914)), 0, ((Nat.shiftLeft 1 19722)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1386, 0, false, 1386⟩, ⟨(some 1), 15434, 9, false, 1386⟩, ⟨(some 2), 3950, 10, true, 1111⟩, ⟨(some 4), 1709, 10, true, 1312⟩], 0x800004020000000000000000000000000000800000⟩, 0⟩,
  ⟨⟨1050, 0, []⟩, ⟨1050, #v[0, 0, 0, ((Nat.shiftLeft 1 11431) ||| (Nat.shiftLeft 1 15984) ||| (Nat.shiftLeft 1 37538)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 144) ||| (Nat.shiftLeft 1 37538)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1034, 0, false, 1034⟩], 0x80000000000000000000000000000040000000000⟩, 0⟩,
  ⟨⟨1111, 0, []⟩, ⟨1111, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19431)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1828, 0, false, 1828⟩], 0x80000000000000000000000000000⟩, 0⟩,
  ⟨⟨1120, 0, []⟩, ⟨1120, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3414)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4704, 10, false, 3978⟩], 0x2000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1138, 0, []⟩, ⟨1138, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4306)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4306)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 26308, 14, false, 1891⟩, ⟨(some 8), 946, 0, false, 946⟩], 0x40000000000000004000000000000000000000⟩, 0⟩,
  ⟨⟨1182, 0, []⟩, ⟨1182, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 15185)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15185)), 0, 0, 0, 0, 0], [⟨(some 1), 15582, 11, false, 1230⟩], 0x100000000000000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨1303, 0, []⟩, ⟨1303, #v[0, 0, ((Nat.shiftLeft 1 2048)), 0, ((Nat.shiftLeft 1 31131)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4207, 15, false, 1182⟩, ⟨(some 3), 4446, 10, false, 3378⟩], 0x1000002000000⟩, 0⟩,
  ⟨⟨1386, 0, []⟩, ⟨1386, #v[0, 0, (decodePositions 4 0x78ca06d900d82004e8), 0, 0, ((Nat.shiftLeft 1 19542) ||| (Nat.shiftLeft 1 21855) ||| (Nat.shiftLeft 1 25636)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6916) ||| (Nat.shiftLeft 1 7012) ||| (Nat.shiftLeft 1 15461)), 0, 0, 0, ((Nat.shiftLeft 1 6916) ||| (Nat.shiftLeft 1 7012) ||| (Nat.shiftLeft 1 15461)), 0, 0, (decodePositions 4 0x78ca06d900d82004e8), 0, 0, 0, ((Nat.shiftLeft 1 19542)), 0], [⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 1), 15786, 5, false, 1034⟩, ⟨(some 3), 4388, 7, false, 2252⟩], 0x10000000000180000000c0000000000c000000000000000a00000001800000⟩, 0⟩
]

private theorem mhnbReplayRows9_1_checked : mhnbReplayRows9_1.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_1_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_1 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
