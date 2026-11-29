module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_44 : List RawMixedReplayRow := [
  ⟨⟨1264, 0, []⟩, ⟨1264, #v[((Nat.shiftLeft 1 39686)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39686)), 0, ((Nat.shiftLeft 1 31269) ||| (Nat.shiftLeft 1 39686)), ((Nat.shiftLeft 1 39686)), 0, ((Nat.shiftLeft 1 39686)), 0, 0, 0, ((Nat.shiftLeft 1 39686)), 0, ((Nat.shiftLeft 1 39686)), 0, 0, ((Nat.shiftLeft 1 39686)), ((Nat.shiftLeft 1 39686)), 0, ((Nat.shiftLeft 1 39686)), 0], [⟨(some 2), 4260, 10, true, 2066⟩, ⟨(some 4), 1496, 6, false, 996⟩, ⟨(some 5), 21437, 10, false, 5219⟩, ⟨(some 6), 26452, 8, false, 1916⟩, ⟨(some 7), 6274, 0, false, 6274⟩], 0x400000200800000010000002000000000020000081400000400000000000008⟩, 0⟩,
  ⟨⟨1265, 0, []⟩, ⟨1265, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19330)), ((Nat.shiftLeft 1 12124)), ((Nat.shiftLeft 1 17124)), ((Nat.shiftLeft 1 31718)), 0, ((Nat.shiftLeft 1 34426)), 0, 0, ((Nat.shiftLeft 1 1915)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1158, 0, false, 1158⟩, ⟨(some 1), 15665, 2, true, 1007⟩, ⟨(some 9), 32933, 7, false, 12574⟩], 0x20000000001000002004010010000000000000000000000000⟩, 0⟩,
  ⟨⟨1266, 0, []⟩, ⟨1266, #v[0, ((Nat.shiftLeft 1 32760)), ((Nat.shiftLeft 1 32760)), ((Nat.shiftLeft 1 4540)), 0, 0, ((Nat.shiftLeft 1 25019) ||| (Nat.shiftLeft 1 32760)), ((Nat.shiftLeft 1 6067)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32760)), ((Nat.shiftLeft 1 13369)), 0, 0, 0, 0, 0], [⟨(some 0), 1154, 10, true, 326⟩, ⟨(some 8), 1213, 3, true, 954⟩, ⟨(some 9), 32947, 10, true, 12956⟩], 0x8010000000000000000000000000004018000000000480100000⟩, 0⟩,
  ⟨⟨1267, 0, []⟩, ⟨1267, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26210)), 0, 0, ((Nat.shiftLeft 1 26210)), 0, 0, 0, 0], [⟨(some 0), 1155, 10, true, 335⟩], 0x40000000200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1269, 0, []⟩, ⟨1269, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34094)), 0, 0, 0, ((Nat.shiftLeft 1 18946)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1500, 6, false, 852⟩, ⟨(some 7), 6282, 3, false, 1270⟩], 0x2000000000100000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1270, 0, []⟩, ⟨1270, #v[((Nat.shiftLeft 1 8043)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28092)), 0, ((Nat.shiftLeft 1 29228)), 0, ((Nat.shiftLeft 1 36045)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1157, 10, true, 327⟩, ⟨(some 1), 15670, 2, true, 1015⟩, ⟨(some 9), 32949, 6, false, 6209⟩], 0x8000010000040000000000000000400⟩, 0⟩,
  ⟨⟨1271, 0, []⟩, ⟨1271, #v[0, ((Nat.shiftLeft 1 220)), 0, 0, ((Nat.shiftLeft 1 220) ||| (Nat.shiftLeft 1 1744) ||| (Nat.shiftLeft 1 6265)), 0, ((Nat.shiftLeft 1 21300) ||| (Nat.shiftLeft 1 31623)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1744) ||| (Nat.shiftLeft 1 2958)), 0, ((Nat.shiftLeft 1 13570) ||| (Nat.shiftLeft 1 19673)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30890)), ((Nat.shiftLeft 1 6265) ||| (Nat.shiftLeft 1 38410) ||| (Nat.shiftLeft 1 39196))], [⟨(some 1), 15671, 2, true, 1031⟩, ⟨(some 3), 4494, 10, false, 1220⟩, ⟨(some 5), 21450, 3, false, 1171⟩, ⟨(some 6), 26468, 7, false, 7867⟩, ⟨(some 8), 1214, 6, true, 320⟩, ⟨(some 9), 32948, 7, false, 12548⟩], 0x900100000000000020200080000000000000000000000008000041000000040000⟩, 0⟩,
  ⟨⟨1279, 0, []⟩, ⟨1279, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 23082)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32913, 6, false, 6929⟩], 0x40000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_44_checked : mhnbReplayRows12_44.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_44_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_44 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_44_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
