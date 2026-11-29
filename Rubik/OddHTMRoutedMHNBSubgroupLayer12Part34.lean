module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_34 : List RawMixedReplayRow := [
  ⟨⟨1103, 0, []⟩, ⟨1103, #v[0, 0, ((Nat.shiftLeft 1 15755)), 0, 0, 0, ((Nat.shiftLeft 1 2565)), 0, 0, ((Nat.shiftLeft 1 15755)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32779, 1, true, 4006⟩], 0x2000000010000000000100000000⟩, 0⟩,
  ⟨⟨1107, 0, []⟩, ⟨1107, #v[0, 0, 0, ((Nat.shiftLeft 1 37367)), 0, 0, ((Nat.shiftLeft 1 25683)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29578)), 0, ((Nat.shiftLeft 1 32912)), 0, 0], [⟨(some 0), 1315, 12, true, 877⟩, ⟨(some 2), 3995, 10, false, 1169⟩, ⟨(some 7), 6027, 9, true, 5817⟩], 0x10002000000000000000000000000000000000000080000001000000000⟩, 0⟩,
  ⟨⟨1108, 0, []⟩, ⟨1108, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 50)), 0, 0, ((Nat.shiftLeft 1 9566)), ((Nat.shiftLeft 1 50)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39775)), 0, 0, 0, 0], [⟨(some 2), 3991, 10, false, 1196⟩, ⟨(some 7), 6028, 14, false, 1192⟩], 0x100000000000040004000000020000000000000000000000000000⟩, 0⟩,
  ⟨⟨1111, 0, []⟩, ⟨1111, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24259)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28537)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13398)), 0, 0, ((Nat.shiftLeft 1 24243)), ((Nat.shiftLeft 1 36082)), 0, 0, 0], [⟨(some 0), 1312, 0, false, 1312⟩, ⟨(some 2), 3996, 9, false, 2604⟩, ⟨(some 6), 26329, 4, true, 1978⟩], 0x800100000008000000000000000008000000000000400000000000000⟩, 0⟩,
  ⟨⟨1112, 0, []⟩, ⟨1112, #v[((Nat.shiftLeft 1 14106) ||| (Nat.shiftLeft 1 16511)), 0, ((Nat.shiftLeft 1 5796) ||| (Nat.shiftLeft 1 22061)), ((Nat.shiftLeft 1 14106) ||| (Nat.shiftLeft 1 16511)), 0, 0, 0, ((Nat.shiftLeft 1 16511)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35518)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15117)), 0], [⟨(some 0), 1309, 0, false, 1309⟩, ⟨(some 1), 15512, 11, false, 1126⟩, ⟨(some 9), 32810, 6, true, 2614⟩], 0x1000000000000000000000000001000000000000000080000000080500000006⟩, 0⟩,
  ⟨⟨1113, 0, []⟩, ⟨1113, #v[0, 0, 0, ((Nat.shiftLeft 1 15313)), 0, ((Nat.shiftLeft 1 15313)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15313)), ((Nat.shiftLeft 1 15313)), 0, ((Nat.shiftLeft 1 15313) ||| (Nat.shiftLeft 1 34762)), 0, 0, ((Nat.shiftLeft 1 15313)), 0, 0, 0, 0], [⟨(some 2), 4000, 10, false, 2608⟩, ⟨(some 4), 1824, 5, true, 388⟩], 0x100000002000002010000000000000000000000400001000000000⟩, 0⟩,
  ⟨⟨1115, 0, []⟩, ⟨1115, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 599)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1043)), 0, 0, ((Nat.shiftLeft 1 10882)), 0, 0, 0, 0, 0, 0], [⟨(some 7), 6035, 0, false, 6035⟩, ⟨(some 8), 887, 0, false, 887⟩, ⟨(some 9), 32813, 13, true, 7642⟩], 0x10000000040000000000000000000000000040000000000000⟩, 0⟩,
  ⟨⟨1118, 0, []⟩, ⟨1118, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 33735)), ((Nat.shiftLeft 1 1533)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20412)), ((Nat.shiftLeft 1 16501)), ((Nat.shiftLeft 1 39778)), 0, 0, 0, ((Nat.shiftLeft 1 4804)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4002, 10, true, 3985⟩, ⟨(some 5), 20940, 6, true, 781⟩], 0x800000000008010020000000000002000800000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_34_checked : mhnbReplayRows12_34.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_34_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_34 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_34_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
