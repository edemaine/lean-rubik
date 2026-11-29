module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_133 : List RawMixedReplayRow := [
  ⟨⟨9681, 0, []⟩, ⟨9681, #v[((Nat.shiftLeft 1 13768)), 0, ((Nat.shiftLeft 1 35372)), 0, ((Nat.shiftLeft 1 16160) ||| (Nat.shiftLeft 1 29884)), 0, 0, 0, ((Nat.shiftLeft 1 34866)), ((Nat.shiftLeft 1 17349)), 0, ((Nat.shiftLeft 1 37482)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2634)), ((Nat.shiftLeft 1 17349)), ((Nat.shiftLeft 1 34866)), 0, 0, ((Nat.shiftLeft 1 34866)), 0], [⟨(some 2), 6823, 0, false, 6823⟩, ⟨(some 4), 8914, 8, false, 6823⟩, ⟨(some 5), 4773, 10, true, 2129⟩, ⟨(some 7), 29955, 4, true, 2129⟩, ⟨(some 8), 35605, 2, true, 405⟩], 0x80000000400801000000000000000040000200200000000030000002000020⟩, 0⟩,
  ⟨⟨9745, 0, []⟩, ⟨9745, #v[0, 0, ((Nat.shiftLeft 1 17058) ||| (Nat.shiftLeft 1 32000)), 0, ((Nat.shiftLeft 1 7670) ||| (Nat.shiftLeft 1 32000)), 0, ((Nat.shiftLeft 1 32000)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20397)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9160) ||| (Nat.shiftLeft 1 32000)), 0, 0, ((Nat.shiftLeft 1 7670)), 0, 0], [⟨(some 0), 7797, 7, false, 6275⟩, ⟨(some 9), 9774, 14, true, 3404⟩], 0x2000000010080000000000000002000000000000010000040000100000000⟩, 0⟩,
  ⟨⟨11537, 0, []⟩, ⟨11537, #v[((Nat.shiftLeft 1 36409)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13291) ||| (Nat.shiftLeft 1 27051)), 0, ((Nat.shiftLeft 1 22345)), 0, 0, 0, ((Nat.shiftLeft 1 21863)), 0, (decodePositions 4 0xf93e1e990242080599), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27051))], [⟨(some 0), 11526, 5, false, 136⟩, ⟨(some 1), 5177, 0, false, 5177⟩, ⟨(some 2), 31532, 1, false, 11708⟩, ⟨(some 4), 19676, 13, false, 11708⟩, ⟨(some 9), 22085, 10, false, 5224⟩], 0x4000000000000020300000800000000040000050000000000000000000000004⟩, 0⟩,
  ⟨⟨11540, 0, []⟩, ⟨11540, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19584)), 0, 0, 0, ((Nat.shiftLeft 1 12336) ||| (Nat.shiftLeft 1 30618)), ((Nat.shiftLeft 1 20648)), ((Nat.shiftLeft 1 12336) ||| (Nat.shiftLeft 1 30618)), 0, 0, 0, ((Nat.shiftLeft 1 12336) ||| (Nat.shiftLeft 1 30618)), ((Nat.shiftLeft 1 14181) ||| (Nat.shiftLeft 1 28982)), 0, 0, 0, ((Nat.shiftLeft 1 31773)), 0, ((Nat.shiftLeft 1 20648)), ((Nat.shiftLeft 1 30618))], [⟨(some 8), 13065, 6, true, 7408⟩, ⟨(some 9), 22103, 4, true, 7408⟩], 0x401000002000000000060040000000000c01003000000000020000000000000000⟩, 0⟩,
  ⟨⟨11561, 0, []⟩, ⟨11561, #v[0, ((Nat.shiftLeft 1 22775)), 0, 0, ((Nat.shiftLeft 1 22775)), 0, ((Nat.shiftLeft 1 21329)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22775)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 39509, 13, false, 14086⟩, ⟨(some 9), 22157, 10, false, 5225⟩], 0x400000000000000000400040000000200000⟩, 0⟩,
  ⟨⟨11564, 0, []⟩, ⟨11564, #v[0, ((Nat.shiftLeft 1 13012) ||| (Nat.shiftLeft 1 18206) ||| (Nat.shiftLeft 1 25251)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22984)), 0, ((Nat.shiftLeft 1 22315)), ((Nat.shiftLeft 1 15163)), 0, 0, ((Nat.shiftLeft 1 4033) ||| (Nat.shiftLeft 1 13012) ||| (Nat.shiftLeft 1 22315)), 0, 0, 0, 0, 0, (decodePositions 4 0x13748229883dcd03b3b), 0, ((Nat.shiftLeft 1 216) ||| (Nat.shiftLeft 1 13012))], [⟨(some 0), 11616, 8, false, 64⟩, ⟨(some 1), 5204, 0, false, 5204⟩, ⟨(some 8), 12992, 9, true, 1240⟩, ⟨(some 9), 22175, 13, true, 7137⟩], 0x804001030000000000000080000000004800002000000000000000000000302000⟩, 0⟩,
  ⟨⟨11565, 0, []⟩, ⟨11565, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4735)), 0, 0, ((Nat.shiftLeft 1 2217) ||| (Nat.shiftLeft 1 28998)), ((Nat.shiftLeft 1 35634)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31036)), ((Nat.shiftLeft 1 19874))], [⟨(some 0), 11617, 3, false, 160⟩, ⟨(some 1), 5205, 0, false, 5205⟩, ⟨(some 8), 12993, 9, true, 6280⟩, ⟨(some 9), 22174, 13, true, 7107⟩], 0x8008000000000000000000000000000000009020000010000000000000000000⟩, 0⟩,
  ⟨⟨11589, 0, []⟩, ⟨11589, #v[0, 0, 0, ((Nat.shiftLeft 1 12704)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12704)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 52)), 0], [⟨(some 0), 11593, 8, false, 184⟩, ⟨(some 1), 5229, 0, false, 5229⟩], 0x8000000000000000000000000000000000000040000000000000800000000⟩, 0⟩
]

private theorem mhnbReplayRows12_133_checked : mhnbReplayRows12_133.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_133_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_133 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_133_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
