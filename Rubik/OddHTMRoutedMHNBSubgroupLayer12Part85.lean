module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_85 : List RawMixedReplayRow := [
  ⟨⟨5224, 0, []⟩, ⟨5224, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24765)), 0, 0, ((Nat.shiftLeft 1 24765)), 0, 0, 0, 0], [⟨(some 0), 5239, 0, false, 5239⟩], 0x40000000200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5225, 0, []⟩, ⟨5225, #v[0, ((Nat.shiftLeft 1 7476)), ((Nat.shiftLeft 1 35989)), ((Nat.shiftLeft 1 12324) ||| (Nat.shiftLeft 1 34976)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34976)), 0, ((Nat.shiftLeft 1 10102)), ((Nat.shiftLeft 1 34976)), ((Nat.shiftLeft 1 10098)), ((Nat.shiftLeft 1 6133)), 0, 0], [⟨(some 0), 5238, 9, true, 2287⟩, ⟨(some 2), 5106, 14, false, 338⟩, ⟨(some 4), 5708, 11, false, 5372⟩, ⟨(some 5), 2320, 10, false, 2008⟩, ⟨(some 6), 23200, 12, true, 5867⟩, ⟨(some 7), 25360, 2, false, 1829⟩, ⟨(some 8), 39977, 1, true, 3449⟩], 0x400200404000000200000000000000000000000000000000048002020000⟩, 0⟩,
  ⟨⟨5228, 0, []⟩, ⟨5228, #v[0, ((Nat.shiftLeft 1 17283) ||| (Nat.shiftLeft 1 25808)), ((Nat.shiftLeft 1 16360) ||| (Nat.shiftLeft 1 18952)), 0, ((Nat.shiftLeft 1 11622)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18952) ||| (Nat.shiftLeft 1 24941) ||| (Nat.shiftLeft 1 34159)), 0, ((Nat.shiftLeft 1 11622)), ((Nat.shiftLeft 1 18952)), 0, 0, ((Nat.shiftLeft 1 22546) ||| (Nat.shiftLeft 1 34978) ||| (Nat.shiftLeft 1 36452)), 0, ((Nat.shiftLeft 1 17283)), ((Nat.shiftLeft 1 11622) ||| (Nat.shiftLeft 1 19521) ||| (Nat.shiftLeft 1 24731)), 0, 0, ((Nat.shiftLeft 1 35376) ||| (Nat.shiftLeft 1 38840)), 0, ((Nat.shiftLeft 1 17283) ||| (Nat.shiftLeft 1 25808))], [⟨(some 0), 5232, 3, true, 79⟩, ⟨(some 1), 11588, 13, true, 11564⟩, ⟨(some 8), 39980, 1, true, 3596⟩, ⟨(some 9), 8829, 11, true, 7409⟩], 0x8000010000000100a0000000c00000004800000020000000000040000001200000⟩, 0⟩,
  ⟨⟨5229, 0, []⟩, ⟨5229, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17117)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 23204, 13, false, 6356⟩], 0x200000000000000000000000000000⟩, 0⟩,
  ⟨⟨5231, 0, []⟩, ⟨5231, #v[0, ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 26841)), (decodePositions 4 0x841e0afc414a482479), 0, (decodePositions 4 0xc4e60ea5414a481288), 0, 0, 0, 0, (decodePositions 4 0x12c0a0a524087d00151), 0, ((Nat.shiftLeft 1 3356) ||| (Nat.shiftLeft 1 17212)), ((Nat.shiftLeft 1 4744) ||| (Nat.shiftLeft 1 9337) ||| (Nat.shiftLeft 1 30931)), ((Nat.shiftLeft 1 38588)), 0, 0, ((Nat.shiftLeft 1 38588)), (decodePositions 5 0x6273048f2038180592003c9), (decodePositions 4 0xf03a1908c3139805df), 0, 0, ((Nat.shiftLeft 1 3590) ||| (Nat.shiftLeft 1 24565)), 0, 0], [⟨(some 0), 5236, 8, false, 1927⟩, ⟨(some 1), 11591, 3, false, 5920⟩, ⟨(some 2), 5094, 9, false, 145⟩, ⟨(some 3), 5583, 11, false, 5387⟩, ⟨(some 4), 5702, 11, false, 5362⟩, ⟨(some 5), 2323, 3, false, 955⟩, ⟨(some 6), 23203, 2, false, 5387⟩, ⟨(some 7), 25363, 11, true, 2381⟩, ⟨(some 8), 39983, 15, false, 3479⟩, ⟨(some 9), 8827, 11, true, 8789⟩], 0x1800000002c10c0200000001004a8080004100000000000250000a2044000⟩, 0⟩,
  ⟨⟨5239, 0, []⟩, ⟨5239, #v[0, 0, ((Nat.shiftLeft 1 9784) ||| (Nat.shiftLeft 1 13664)), 0, (decodePositions 4 0x11b4a2106c1427811dd), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13664) ||| (Nat.shiftLeft 1 17938) ||| (Nat.shiftLeft 1 33819)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36261)), ((Nat.shiftLeft 1 14806)), 0, 0, 0, 0, 0], [⟨(some 0), 5224, 0, false, 5224⟩, ⟨(some 2), 5143, 13, true, 2287⟩, ⟨(some 5), 2353, 0, false, 2353⟩, ⟨(some 8), 40047, 3, false, 9275⟩, ⟨(some 9), 8841, 5, false, 5913⟩], 0x90000000000000608000000000000000000060000012000000⟩, 0⟩,
  ⟨⟨5243, 0, []⟩, ⟨5243, #v[0, ((Nat.shiftLeft 1 14037)), ((Nat.shiftLeft 1 29927)), ((Nat.shiftLeft 1 35281)), 0, ((Nat.shiftLeft 1 4547)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24113)), 0, ((Nat.shiftLeft 1 15869))], [⟨(some 4), 5744, 11, false, 5254⟩, ⟨(some 5), 2357, 0, false, 2357⟩, ⟨(some 7), 25397, 4, true, 1411⟩, ⟨(some 8), 40048, 0, true, 8560⟩], 0x200000100000000000000000000000000000000000000000002000040010010000⟩, 0⟩,
  ⟨⟨5254, 0, []⟩, ⟨5254, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5501)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29614)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11614, 3, false, 5800⟩, ⟨(some 9), 8853, 13, false, 5921⟩], 0x100000000000000000000080000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_85_checked : mhnbReplayRows12_85.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_85_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_85 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_85_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
