module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_84 : List RawMixedReplayRow := [
  ⟨⟨5199, 0, []⟩, ⟨5199, #v[0, ((Nat.shiftLeft 1 14268)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18650)), ((Nat.shiftLeft 1 12565)), ((Nat.shiftLeft 1 37515)), ((Nat.shiftLeft 1 13241) ||| (Nat.shiftLeft 1 37515)), ((Nat.shiftLeft 1 21768)), 0, 0, 0, ((Nat.shiftLeft 1 8750) ||| (Nat.shiftLeft 1 15237)), 0, ((Nat.shiftLeft 1 34546)), 0, 0, 0, ((Nat.shiftLeft 1 861))], [⟨(some 0), 5267, 11, true, 5195⟩, ⟨(some 2), 5085, 13, true, 2301⟩, ⟨(some 7), 25381, 11, true, 867⟩, ⟨(some 8), 39997, 11, false, 9029⟩, ⟨(some 9), 8775, 13, false, 5195⟩], 0x10000000000040010400000000200100200008010000000000000000000100000⟩, 0⟩,
  ⟨⟨5201, 0, []⟩, ⟨5201, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 14733)), 0, ((Nat.shiftLeft 1 14733) ||| (Nat.shiftLeft 1 36179)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24539)), 0, 0, ((Nat.shiftLeft 1 8806)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5262, 5, false, 2287⟩, ⟨(some 1), 11561, 0, false, 11561⟩, ⟨(some 9), 8777, 13, false, 5205⟩], 0x400000001000000000000000010080000200000000000⟩, 0⟩,
  ⟨⟨5204, 0, []⟩, ⟨5204, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15909)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15582)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5069, 7, true, 3388⟩, ⟨(some 8), 40005, 0, true, 7889⟩], 0x10000000000008000000000000000000⟩, 0⟩,
  ⟨⟨5205, 0, []⟩, ⟨5205, #v[0, 0, ((Nat.shiftLeft 1 7951) ||| (Nat.shiftLeft 1 8457)), 0, ((Nat.shiftLeft 1 7951) ||| (Nat.shiftLeft 1 8457)), ((Nat.shiftLeft 1 11628)), ((Nat.shiftLeft 1 22610)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2225) ||| (Nat.shiftLeft 1 39502)), 0, 0, 0, ((Nat.shiftLeft 1 8457)), 0, 0, ((Nat.shiftLeft 1 8457)), 0, 0, ((Nat.shiftLeft 1 8457)), 0, ((Nat.shiftLeft 1 8457))], [⟨(some 2), 5068, 14, false, 468⟩, ⟨(some 3), 5559, 0, true, 5339⟩, ⟨(some 4), 5680, 11, false, 5488⟩, ⟨(some 5), 2348, 0, false, 2348⟩, ⟨(some 6), 23228, 12, true, 6823⟩], 0x100000080000002000000010000000000090000000000000201003000028000000⟩, 0⟩,
  ⟨⟨5207, 0, []⟩, ⟨5207, #v[((Nat.shiftLeft 1 22678)), 0, 0, ((Nat.shiftLeft 1 22678)), 0, ((Nat.shiftLeft 1 22678)), 0, ((Nat.shiftLeft 1 22678)), ((Nat.shiftLeft 1 22678)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22678)), 0, 0, ((Nat.shiftLeft 1 22678)), 0, 0, 0, ((Nat.shiftLeft 1 22678)), 0, 0, 0], [⟨(some 3), 5561, 0, true, 5397⟩, ⟨(some 6), 23227, 4, true, 6274⟩], 0x100000000001000000008000000000000801000004000002000000010⟩, 0⟩,
  ⟨⟨5215, 0, []⟩, ⟨5215, #v[0, 0, ((Nat.shiftLeft 1 17777) ||| (Nat.shiftLeft 1 23844) ||| (Nat.shiftLeft 1 26864)), 0, (decodePositions 5 0x9263100081a3c01d9801511), 0, 0, 0, 0, 0, 0, (decodePositions 4 0x118a42067c1be8802c2), ((Nat.shiftLeft 1 13384) ||| (Nat.shiftLeft 1 14289) ||| (Nat.shiftLeft 1 23844)), 0, 0, 0, 0, (decodePositions 7 0x2067c3b37868f00ba480df440a888003f), (decodePositions 5 0x86c80ba480ecc01be880639), 0, 0, (decodePositions 5 0x819f0ba48153701be8829db), 0, 0], [⟨(some 0), 5248, 11, true, 5224⟩, ⟨(some 1), 11575, 5, true, 5224⟩, ⟨(some 8), 39967, 15, false, 3476⟩, ⟨(some 9), 8809, 4, false, 3476⟩], 0x20300000181b0300000000000406804000000000000000040400181000000⟩, 0⟩,
  ⟨⟨5219, 0, []⟩, ⟨5219, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18718)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10125)), ((Nat.shiftLeft 1 2145)), 0, 0, (decodePositions 7 0x253703c3485fa80923c03084043080622), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5247, 11, true, 5223⟩, ⟨(some 1), 11579, 5, true, 6664⟩, ⟨(some 9), 8813, 8, false, 1953⟩], 0x40600000200004000000000000000000100000000000000⟩, 0⟩,
  ⟨⟨5223, 0, []⟩, ⟨5223, #v[((Nat.shiftLeft 1 7912)), 0, ((Nat.shiftLeft 1 12255) ||| (Nat.shiftLeft 1 20959) ||| (Nat.shiftLeft 1 26043)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24868)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39433)), ((Nat.shiftLeft 1 39480)), 0, 0, 0, ((Nat.shiftLeft 1 17329)), 0], [⟨(some 0), 5243, 0, false, 5243⟩, ⟨(some 1), 11583, 3, false, 6760⟩, ⟨(some 2), 5111, 13, true, 2289⟩, ⟨(some 6), 23197, 2, false, 5363⟩], 0x200000000000080200000000000004000000000000000000000000001800008⟩, 0⟩
]

private theorem mhnbReplayRows12_84_checked : mhnbReplayRows12_84.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_84_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_84 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_84_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
