module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_45 : List RawMixedReplayRow := [
  ⟨⟨1280, 0, []⟩, ⟨1280, #v[0, 0, ((Nat.shiftLeft 1 28304)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 922)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 6288, 6, false, 790⟩, ⟨(some 8), 1315, 12, true, 877⟩], 0x10000000000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨1282, 0, []⟩, ⟨1282, #v[((Nat.shiftLeft 1 23385) ||| (Nat.shiftLeft 1 35889) ||| (Nat.shiftLeft 1 38860)), (decodePositions 4 0x1304a23cbc46f405cd5), ((Nat.shiftLeft 1 28539) ||| (Nat.shiftLeft 1 28555)), (decodePositions 4 0x136d425f3011d80191d), ((Nat.shiftLeft 1 23529) ||| (Nat.shiftLeft 1 23765) ||| (Nat.shiftLeft 1 27291)), ((Nat.shiftLeft 1 3864) ||| (Nat.shiftLeft 1 18610) ||| (Nat.shiftLeft 1 38860)), (decodePositions 5 0x96350f8561d4942e6a83995), 0, ((Nat.shiftLeft 1 36494)), (decodePositions 4 0x120fe23cbc474482ef8), 0, (decodePositions 5 0x907f0b9aa16fa424e18306d), ((Nat.shiftLeft 1 18883) ||| (Nat.shiftLeft 1 23529)), ((Nat.shiftLeft 1 22580)), 0, ((Nat.shiftLeft 1 23765) ||| (Nat.shiftLeft 1 25500)), 0, ((Nat.shiftLeft 1 35946)), 0, (decodePositions 5 0x95e2100721f43c3845851a7), (decodePositions 5 0x97cc05dc60b754106180f18), (decodePositions 4 0x120fe235b42df482cfe), ((Nat.shiftLeft 1 1672) ||| (Nat.shiftLeft 1 25664) ||| (Nat.shiftLeft 1 36494)), ((Nat.shiftLeft 1 23765) ||| (Nat.shiftLeft 1 35946) ||| (Nat.shiftLeft 1 39341))], [⟨(some 0), 1142, 0, false, 1142⟩, ⟨(some 1), 15682, 11, false, 950⟩, ⟨(some 2), 4281, 0, true, 1991⟩, ⟨(some 3), 4546, 5, false, 874⟩, ⟨(some 4), 1449, 0, false, 1449⟩, ⟨(some 8), 1316, 0, false, 1316⟩, ⟨(some 9), 32915, 8, false, 7173⟩], 0xd80903606c040000200040400008402c040010120000188b0820280c80305600⟩, 0⟩,
  ⟨⟨1283, 0, []⟩, ⟨1283, #v[((Nat.shiftLeft 1 21738)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21738)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21738)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1448, 9, true, 852⟩, ⟨(some 5), 21401, 15, true, 7151⟩], 0x20000000000000200000000000000000000040⟩, 0⟩,
  ⟨⟨1284, 0, []⟩, ⟨1284, #v[0, ((Nat.shiftLeft 1 16509)), 0, ((Nat.shiftLeft 1 16565)), 0, ((Nat.shiftLeft 1 34858)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34858)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34858)), 0, ((Nat.shiftLeft 1 16565)), 0], [⟨(some 2), 4291, 10, false, 1435⟩, ⟨(some 4), 1459, 3, false, 852⟩, ⟨(some 5), 21386, 9, false, 1244⟩], 0x80000200000000000000010000000000000000000000001000004000004000⟩, 0⟩,
  ⟨⟨1287, 0, []⟩, ⟨1287, #v[0, 0, ((Nat.shiftLeft 1 12057) ||| (Nat.shiftLeft 1 18477) ||| (Nat.shiftLeft 1 30699)), ((Nat.shiftLeft 1 19331) ||| (Nat.shiftLeft 1 39489)), ((Nat.shiftLeft 1 11643) ||| (Nat.shiftLeft 1 12057)), 0, 0, ((Nat.shiftLeft 1 20498) ||| (Nat.shiftLeft 1 39489)), 0, ((Nat.shiftLeft 1 5777) ||| (Nat.shiftLeft 1 25305)), 0, 0, 0, ((Nat.shiftLeft 1 5836)), 0, ((Nat.shiftLeft 1 25358) ||| (Nat.shiftLeft 1 30699) ||| (Nat.shiftLeft 1 34970)), 0, ((Nat.shiftLeft 1 16185) ||| (Nat.shiftLeft 1 29880) ||| (Nat.shiftLeft 1 30699)), 0, ((Nat.shiftLeft 1 5836)), ((Nat.shiftLeft 1 20498)), ((Nat.shiftLeft 1 29676)), ((Nat.shiftLeft 1 19331) ||| (Nat.shiftLeft 1 39489)), ((Nat.shiftLeft 1 5336) ||| (Nat.shiftLeft 1 11340))], [⟨(some 2), 4294, 10, false, 1408⟩, ⟨(some 3), 4551, 0, true, 2003⟩, ⟨(some 4), 1462, 7, false, 64⟩, ⟨(some 5), 21385, 12, true, 1231⟩, ⟨(some 6), 26427, 2, true, 7675⟩, ⟨(some 7), 6297, 5, false, 6201⟩, ⟨(some 8), 1302, 0, false, 1302⟩, ⟨(some 9), 32907, 5, false, 6880⟩], 0x100182000080100010400041000004000000000080000500000010004082000000⟩, 0⟩,
  ⟨⟨1291, 0, []⟩, ⟨1291, #v[((Nat.shiftLeft 1 8387)), 0, ((Nat.shiftLeft 1 21690) ||| (Nat.shiftLeft 1 23404) ||| (Nat.shiftLeft 1 40251)), ((Nat.shiftLeft 1 23781)), 0, ((Nat.shiftLeft 1 8380) ||| (Nat.shiftLeft 1 12453)), ((Nat.shiftLeft 1 37390)), ((Nat.shiftLeft 1 6259) ||| (Nat.shiftLeft 1 9228) ||| (Nat.shiftLeft 1 14082)), ((Nat.shiftLeft 1 23761)), 0, ((Nat.shiftLeft 1 23781)), ((Nat.shiftLeft 1 9255) ||| (Nat.shiftLeft 1 30182)), 0, ((Nat.shiftLeft 1 9228)), ((Nat.shiftLeft 1 23781)), 0, ((Nat.shiftLeft 1 27929)), 0, ((Nat.shiftLeft 1 10260)), ((Nat.shiftLeft 1 12449)), 0, 0, ((Nat.shiftLeft 1 9228)), 0], [⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0x200000000080080001000080040000008800000029080090000040081000002⟩, 0⟩,
  ⟨⟨1292, 0, []⟩, ⟨1292, #v[0, ((Nat.shiftLeft 1 35374)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35374)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4289, 0, true, 1845⟩], 0x40000000000000000000004000⟩, 0⟩,
  ⟨⟨1302, 0, []⟩, ⟨1302, #v[0, 0, ((Nat.shiftLeft 1 3138) ||| (Nat.shiftLeft 1 20912)), 0, ((Nat.shiftLeft 1 16180)), 0, ((Nat.shiftLeft 1 5927)), 0, 0, ((Nat.shiftLeft 1 3138)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 77)), 0, 0], [⟨(some 3), 4447, 10, false, 3402⟩, ⟨(some 6), 26504, 6, false, 5223⟩, ⟨(some 9), 32984, 6, false, 5489⟩], 0x80000000000000000000000000000002000000010000001000120000000⟩, 0⟩
]

private theorem mhnbReplayRows12_45_checked : mhnbReplayRows12_45.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_45_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_45 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_45_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
