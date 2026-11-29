module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_1 : List RawMixedReplayRow := [
  ⟨⟨32, 0, []⟩, ⟨32, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5850)), 0, 0, ((Nat.shiftLeft 1 39671)), 0, 0, ((Nat.shiftLeft 1 8456)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11486))], [⟨(some 3), 630, 11, true, 318⟩, ⟨(some 8), 4346, 10, false, 3666⟩, ⟨(some 9), 30512, 2, false, 2663⟩], 0x800000000000010000000002000000200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨34, 0, []⟩, ⟨34, #v[0, ((Nat.shiftLeft 1 2204)), 0, 0, ((Nat.shiftLeft 1 2204)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4857)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 110, 0, true, 104⟩, ⟨(some 1), 15874, 5, true, 1868⟩], 0x8000000000000000000200000001000⟩, 0⟩,
  ⟨⟨35, 0, []⟩, ⟨35, #v[0, ((Nat.shiftLeft 1 34734)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20249)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4683)), ((Nat.shiftLeft 1 34734)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8932) ||| (Nat.shiftLeft 1 20249)), 0, 0], [⟨(some 4), 153, 0, false, 153⟩, ⟨(some 8), 4349, 0, true, 2907⟩, ⟨(some 9), 30515, 2, false, 1967⟩], 0x3000000000000000080008000000000001000000000000000000000200000⟩, 0⟩,
  ⟨⟨36, 0, []⟩, ⟨36, #v[0, ((Nat.shiftLeft 1 10562)), ((Nat.shiftLeft 1 11160)), 0, ((Nat.shiftLeft 1 10562)), 0, ((Nat.shiftLeft 1 10562)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3977) ||| (Nat.shiftLeft 1 10562)), 0, 0, ((Nat.shiftLeft 1 10562)), 0, 0, ((Nat.shiftLeft 1 10562)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1040) ||| (Nat.shiftLeft 1 10562))], [⟨(some 0), 105, 0, true, 95⟩, ⟨(some 2), 522, 12, false, 145⟩, ⟨(some 5), 22382, 6, false, 955⟩, ⟨(some 6), 27396, 6, false, 2124⟩, ⟨(some 7), 7982, 13, false, 955⟩], 0x280000000000000200000001000000180000000000000000200000800000880000⟩, 0⟩,
  ⟨⟨37, 0, []⟩, ⟨37, #v[((Nat.shiftLeft 1 15744)), ((Nat.shiftLeft 1 20497) ||| (Nat.shiftLeft 1 35204)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20534)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28413)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15877, 3, false, 1868⟩, ⟨(some 2), 523, 12, true, 325⟩, ⟨(some 8), 4359, 10, false, 1485⟩, ⟨(some 9), 30517, 12, false, 225⟩], 0x800000000000000000000000010000000000000102008⟩, 0⟩,
  ⟨⟨40, 0, []⟩, ⟨40, #v[0, ((Nat.shiftLeft 1 29331) ||| (Nat.shiftLeft 1 34268)), ((Nat.shiftLeft 1 15316)), ((Nat.shiftLeft 1 24431)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21788) ||| (Nat.shiftLeft 1 39586)), 0, 0, ((Nat.shiftLeft 1 19303) ||| (Nat.shiftLeft 1 39586)), 0, ((Nat.shiftLeft 1 5665) ||| (Nat.shiftLeft 1 21788)), (decodePositions 5 0x9aa210bb818e642a8e029cb), 0, ((Nat.shiftLeft 1 4999)), 0, 0, ((Nat.shiftLeft 1 21788))], [⟨(some 0), 103, 0, true, 79⟩, ⟨(some 1), 15880, 9, true, 11564⟩, ⟨(some 8), 4361, 7, true, 1473⟩, ⟨(some 9), 30520, 2, false, 1943⟩], 0x4000000040018190100000400000002000000000000000000000000900202000⟩, 0⟩,
  ⟨⟨44, 0, []⟩, ⟨44, #v[0, ((Nat.shiftLeft 1 26037) ||| (Nat.shiftLeft 1 28552) ||| (Nat.shiftLeft 1 33062)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21681)), 0, 0, ((Nat.shiftLeft 1 413)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 96, 4, false, 1⟩, ⟨(some 1), 15884, 0, false, 15884⟩, ⟨(some 8), 4365, 7, false, 2249⟩, ⟨(some 9), 30524, 2, false, 2732⟩], 0x2000001000000000000000000000202000⟩, 0⟩,
  ⟨⟨45, 0, []⟩, ⟨45, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 31772)), 0, ((Nat.shiftLeft 1 2451) ||| (Nat.shiftLeft 1 34445)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2451)), 0, 0], [⟨(some 0), 97, 10, false, 73⟩, ⟨(some 2), 508, 11, false, 468⟩], 0x40000000000000000000000000000000000000000200000200000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_1_checked : mhnbReplayRows12_1.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_1_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_1 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
