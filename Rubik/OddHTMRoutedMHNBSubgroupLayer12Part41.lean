module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_41 : List RawMixedReplayRow := [
  ⟨⟨1217, 0, []⟩, ⟨1217, #v[0, 0, 0, ((Nat.shiftLeft 1 26752)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32885, 1, false, 2096⟩], 0x80000000000⟩, 0⟩,
  ⟨⟨1220, 0, []⟩, ⟨1220, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18479)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30579)), 0, 0, ((Nat.shiftLeft 1 30579) ||| (Nat.shiftLeft 1 31703)), 0, 0, 0, 0, 0], [⟨(some 1), 15620, 11, true, 764⟩, ⟨(some 9), 32903, 1, false, 2097⟩], 0x10100000080000000000000000020000000000000000000000000⟩, 0⟩,
  ⟨⟨1221, 0, []⟩, ⟨1221, #v[0, ((Nat.shiftLeft 1 26128)), ((Nat.shiftLeft 1 25168)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25168)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26128))], [⟨(some 8), 1264, 0, false, 1264⟩, ⟨(some 9), 32902, 1, false, 2101⟩], 0x400000000000010000000000000000000000000000000000000000000100100000⟩, 0⟩,
  ⟨⟨1224, 0, []⟩, ⟨1224, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24558)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1231, 0, false, 1231⟩], 0x8000000000000000000⟩, 0⟩,
  ⟨⟨1226, 0, []⟩, ⟨1226, #v[((Nat.shiftLeft 1 3868)), ((Nat.shiftLeft 1 1376)), ((Nat.shiftLeft 1 740)), ((Nat.shiftLeft 1 3868)), 0, 0, 0, ((Nat.shiftLeft 1 3868)), 0, 0, ((Nat.shiftLeft 1 3868) ||| (Nat.shiftLeft 1 17183)), ((Nat.shiftLeft 1 29576)), ((Nat.shiftLeft 1 740) ||| (Nat.shiftLeft 1 5848)), 0, 0, ((Nat.shiftLeft 1 6616)), ((Nat.shiftLeft 1 3868)), ((Nat.shiftLeft 1 31524)), 0, ((Nat.shiftLeft 1 12403)), ((Nat.shiftLeft 1 3868)), 0, 0, 0], [⟨(some 0), 1194, 0, false, 1194⟩, ⟨(some 2), 4244, 10, false, 1375⟩, ⟨(some 3), 4481, 10, false, 1991⟩, ⟨(some 4), 1487, 0, false, 1487⟩, ⟨(some 5), 21414, 6, false, 1375⟩, ⟨(some 6), 26486, 6, false, 1991⟩, ⟨(some 7), 6324, 9, false, 1487⟩], 0x400200001004001000000108010088000000800000000004002040040⟩, 0⟩,
  ⟨⟨1227, 0, []⟩, ⟨1227, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15706)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15627, 11, false, 1195⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1228, 0, []⟩, ⟨1228, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 329)), ((Nat.shiftLeft 1 14514)), ((Nat.shiftLeft 1 329) ||| (Nat.shiftLeft 1 14801)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14514)), 0, 0, 0, ((Nat.shiftLeft 1 14801)), 0, ((Nat.shiftLeft 1 14514)), ((Nat.shiftLeft 1 14801)), 0, 0], [⟨(some 0), 1199, 0, false, 1199⟩, ⟨(some 3), 4479, 10, false, 1965⟩, ⟨(some 6), 26488, 7, false, 7120⟩, ⟨(some 9), 32968, 1, false, 7144⟩], 0x10800000080000000004000000000000000000010080840000000000000⟩, 0⟩,
  ⟨⟨1229, 0, []⟩, ⟨1229, #v[0, 0, ((Nat.shiftLeft 1 11491)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6370)), 0, ((Nat.shiftLeft 1 27672)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26947)), 0, 0, 0, ((Nat.shiftLeft 1 18235) ||| (Nat.shiftLeft 1 26947) ||| (Nat.shiftLeft 1 27409)), 0, ((Nat.shiftLeft 1 31968))], [⟨(some 0), 1198, 0, false, 1198⟩, ⟨(some 1), 15629, 11, false, 1189⟩, ⟨(some 8), 1232, 0, false, 1232⟩], 0x400000010000000000100000000000004000800000000000000000000001000000⟩, 0⟩
]

private theorem mhnbReplayRows12_41_checked : mhnbReplayRows12_41.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_41_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_41 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_41_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
