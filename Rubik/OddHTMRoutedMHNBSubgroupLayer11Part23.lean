module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_23 : List RawMixedReplayRow := [
  ⟨⟨1379, 0, []⟩, ⟨1379, #v[0, ((Nat.shiftLeft 1 35280)), 0, ((Nat.shiftLeft 1 21230) ||| (Nat.shiftLeft 1 29278)), (decodePositions 5 0x8d10113a01741c118d804b1), 0, ((Nat.shiftLeft 1 30583)), ((Nat.shiftLeft 1 11372) ||| (Nat.shiftLeft 1 29278) ||| (Nat.shiftLeft 1 37646)), ((Nat.shiftLeft 1 29278)), (decodePositions 4 0x123021b5502b3c819f9), ((Nat.shiftLeft 1 11342)), ((Nat.shiftLeft 1 18737)), ((Nat.shiftLeft 1 36240)), ((Nat.shiftLeft 1 11023)), ((Nat.shiftLeft 1 19037)), ((Nat.shiftLeft 1 8987) ||| (Nat.shiftLeft 1 35280)), ((Nat.shiftLeft 1 11023) ||| (Nat.shiftLeft 1 19037)), (decodePositions 5 0x8d90113a01f1e82b3c8231b), (decodePositions 5 0x949711b20159e4118d804b1), ((Nat.shiftLeft 1 11023)), ((Nat.shiftLeft 1 21230) ||| (Nat.shiftLeft 1 29278) ||| (Nat.shiftLeft 1 37646)), 0, 0, ((Nat.shiftLeft 1 8987) ||| (Nat.shiftLeft 1 36112))], [⟨(some 0), 1047, 10, true, 1043⟩, ⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩, ⟨(some 7), 6385, 12, true, 3507⟩], 0x50000000600401881504009008010002010008100400504000014004000010000⟩, 0⟩,
  ⟨⟨1383, 0, []⟩, ⟨1383, #v[(decodePositions 4 0x966e0fcdc0fdb8184d), (decodePositions 5 0x87730d34a1711006cb00d85), ((Nat.shiftLeft 1 8829) ||| (Nat.shiftLeft 1 31143)), (decodePositions 6 0x47d887ab80e2461b5ac15a602320), ((Nat.shiftLeft 1 27045)), ((Nat.shiftLeft 1 927) ||| (Nat.shiftLeft 1 8800)), (decodePositions 7 0x247703a4105f4b0ac7a0d8d816dc8227d), (decodePositions 5 0x8a6107e6e0dee815a60184d), ((Nat.shiftLeft 1 11084) ||| (Nat.shiftLeft 1 19514) ||| (Nat.shiftLeft 1 22184)), (decodePositions 10 0x4c1b07f440e9041b3d03412865770c9741711022ac830aa), ((Nat.shiftLeft 1 11084) ||| (Nat.shiftLeft 1 35425)), (decodePositions 4 0x123b81fcb0357083f15), (decodePositions 4 0x1311c1c86838b380a8e), ((Nat.shiftLeft 1 19514) ||| (Nat.shiftLeft 1 31416)), ((Nat.shiftLeft 1 28995) ||| (Nat.shiftLeft 1 35407) ||| (Nat.shiftLeft 1 37829)), (decodePositions 8 0xff7e1fcb03e3b85c44087220b5cc100200ab3), ((Nat.shiftLeft 1 6221) ||| (Nat.shiftLeft 1 16183) ||| (Nat.shiftLeft 1 28995)), (decodePositions 4 0x100b41a948113e80993), (decodePositions 6 0x402d07c770d34a0c2a8113e80d96), ((Nat.shiftLeft 1 31416) ||| (Nat.shiftLeft 1 35407)), (decodePositions 6 0x3d5c044d007e6e0ad300c2680160), ((Nat.shiftLeft 1 29826)), 0, (decodePositions 6 0x402d07fbf0d34a15b480d85807f3)], [⟨(some 0), 1043, 0, false, 1043⟩, ⟨(some 1), 15783, 11, false, 1043⟩, ⟨(some 2), 3790, 10, true, 3507⟩, ⟨(some 3), 4375, 7, true, 2996⟩, ⟨(some 4), 1982, 10, false, 878⟩, ⟨(some 5), 21588, 3, false, 1987⟩, ⟨(some 6), 26584, 2, true, 7408⟩, ⟨(some 7), 6401, 0, false, 6401⟩, ⟨(some 8), 735, 0, true, 731⟩, ⟨(some 9), 33064, 4, false, 6205⟩], 0x2800002022e0c04902c4043100308000806006112060a18100800080b008204222⟩, 0⟩,
  ⟨⟨1385, 0, []⟩, ⟨1385, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15999)), 0, 0, 0, 0, 0], [⟨(some 0), 1038, 0, false, 1038⟩], 0x80000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1386, 0, []⟩, ⟨1386, #v[0, ((Nat.shiftLeft 1 30418)), 0, 0, 0, ((Nat.shiftLeft 1 3508)), ((Nat.shiftLeft 1 30418)), 0, 0, ((Nat.shiftLeft 1 37927)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30418)), 0, 0, 0, ((Nat.shiftLeft 1 30418)), ((Nat.shiftLeft 1 8557) ||| (Nat.shiftLeft 1 25159)), 0], [⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 6), 26568, 4, false, 2252⟩, ⟨(some 8), 738, 0, false, 738⟩], 0x201000000000010000000000000000000000010000008000800000000100000⟩, 0⟩,
  ⟨⟨1391, 0, []⟩, ⟨1391, #v[0, ((Nat.shiftLeft 1 4549)), 0, 0, ((Nat.shiftLeft 1 4549)), 0, ((Nat.shiftLeft 1 4549)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4390, 7, false, 95⟩, ⟨(some 6), 26573, 8, true, 2375⟩], 0x2000001000000008000⟩, 0⟩,
  ⟨⟨1399, 0, []⟩, ⟨1399, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37420)), 0, 0, 0, 0], [⟨(some 4), 1998, 6, true, 1950⟩], 0x400000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1406, 0, []⟩, ⟨1406, #v[0, ((Nat.shiftLeft 1 39568)), 0, ((Nat.shiftLeft 1 4131)), 0, 0, 0, ((Nat.shiftLeft 1 4131)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4131)), 0], [⟨(some 1), 15806, 11, false, 1402⟩, ⟨(some 2), 3839, 10, false, 1257⟩, ⟨(some 3), 4334, 13, true, 61⟩], 0x40000000000000000000000000000000000000000200000000000800004000⟩, 0⟩,
  ⟨⟨1410, 0, []⟩, ⟨1410, #v[0, ((Nat.shiftLeft 1 19085)), ((Nat.shiftLeft 1 19085)), 0, ((Nat.shiftLeft 1 19085)), ((Nat.shiftLeft 1 23023)), 0, 0, 0, ((Nat.shiftLeft 1 19085)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14111) ||| (Nat.shiftLeft 1 19085)), ((Nat.shiftLeft 1 19085) ||| (Nat.shiftLeft 1 25856)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19085))], [⟨(some 4), 2005, 3, true, 955⟩, ⟨(some 5), 21556, 10, true, 5362⟩, ⟨(some 9), 33072, 12, false, 2810⟩], 0x40000000000001803000000000000000000000100000000020004000008010000⟩, 0⟩
]

private theorem mhnbReplayRows11_23_checked : mhnbReplayRows11_23.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_23_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_23 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_23_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
