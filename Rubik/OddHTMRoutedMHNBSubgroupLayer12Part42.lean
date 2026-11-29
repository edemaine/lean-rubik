module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_42 : List RawMixedReplayRow := [
  ⟨⟨1231, 0, []⟩, ⟨1231, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39178)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30094))], [⟨(some 3), 4472, 10, false, 3452⟩, ⟨(some 5), 21421, 10, false, 7436⟩], 0x20000000000000000000000000000000080000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1232, 0, []⟩, ⟨1232, #v[0, 0, ((Nat.shiftLeft 1 7628) ||| (Nat.shiftLeft 1 10917)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7628) ||| (Nat.shiftLeft 1 31729)), ((Nat.shiftLeft 1 30196)), ((Nat.shiftLeft 1 7628)), ((Nat.shiftLeft 1 7287)), 0, 0, ((Nat.shiftLeft 1 7287)), 0, ((Nat.shiftLeft 1 28676)), ((Nat.shiftLeft 1 7287)), 0, 0, ((Nat.shiftLeft 1 7287)), 0, ((Nat.shiftLeft 1 22183) ||| (Nat.shiftLeft 1 31729))], [⟨(some 0), 1189, 0, false, 1189⟩, ⟨(some 1), 15632, 11, false, 1198⟩, ⟨(some 8), 1229, 0, false, 1229⟩, ⟨(some 9), 32958, 9, false, 2722⟩], 0xc000010000000090000000400000002004800010000000000000000100800000⟩, 0⟩,
  ⟨⟨1233, 0, []⟩, ⟨1233, #v[0, ((Nat.shiftLeft 1 2731) ||| (Nat.shiftLeft 1 9290) ||| (Nat.shiftLeft 1 15383)), 0, ((Nat.shiftLeft 1 31047)), 0, 0, ((Nat.shiftLeft 1 15541) ||| (Nat.shiftLeft 1 17180)), ((Nat.shiftLeft 1 31047)), 0, ((Nat.shiftLeft 1 9290) ||| (Nat.shiftLeft 1 21815) ||| (Nat.shiftLeft 1 31045)), 0, ((Nat.shiftLeft 1 2731) ||| (Nat.shiftLeft 1 15541) ||| (Nat.shiftLeft 1 31045)), ((Nat.shiftLeft 1 15541) ||| (Nat.shiftLeft 1 31045)), 0, ((Nat.shiftLeft 1 31047)), 0, ((Nat.shiftLeft 1 31047)), ((Nat.shiftLeft 1 31045)), ((Nat.shiftLeft 1 9290) ||| (Nat.shiftLeft 1 30290) ||| (Nat.shiftLeft 1 31045)), ((Nat.shiftLeft 1 31047)), 0, ((Nat.shiftLeft 1 26902)), 0, ((Nat.shiftLeft 1 15541) ||| (Nat.shiftLeft 1 30290))], [⟨(some 0), 1188, 0, false, 1188⟩, ⟨(some 1), 15633, 11, false, 1199⟩, ⟨(some 3), 4475, 0, true, 3447⟩, ⟨(some 6), 26479, 6, false, 7015⟩, ⟨(some 8), 1228, 0, false, 1228⟩, ⟨(some 9), 32959, 1, false, 7135⟩], 0x10800100000100058010100000400000600c000030000210100000010000003000⟩, 0⟩,
  ⟨⟨1234, 0, []⟩, ⟨1234, #v[0, 0, 0, ((Nat.shiftLeft 1 40305)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34113)), 0, ((Nat.shiftLeft 1 40305)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4230, 10, false, 3506⟩, ⟨(some 3), 4471, 10, false, 3404⟩], 0x800004000000000000000000000000000001000000000⟩, 0⟩,
  ⟨⟨1235, 0, []⟩, ⟨1235, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26551)), 0, ((Nat.shiftLeft 1 4185)), ((Nat.shiftLeft 1 881) ||| (Nat.shiftLeft 1 937)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21408)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3813) ||| (Nat.shiftLeft 1 33559)), 0], [⟨(some 0), 1191, 0, false, 1191⟩, ⟨(some 1), 15635, 11, false, 1191⟩, ⟨(some 8), 1226, 0, false, 1226⟩, ⟨(some 9), 32962, 1, false, 7147⟩], 0x1010000000000000000000000200000000000000060080010000000000000000⟩, 0⟩,
  ⟨⟨1236, 0, []⟩, ⟨1236, #v[((Nat.shiftLeft 1 21560)), 0, ((Nat.shiftLeft 1 1150) ||| (Nat.shiftLeft 1 17733) ||| (Nat.shiftLeft 1 34115)), 0, ((Nat.shiftLeft 1 6386)), 0, ((Nat.shiftLeft 1 6571)), 0, 0, ((Nat.shiftLeft 1 34890)), ((Nat.shiftLeft 1 37542)), 0, ((Nat.shiftLeft 1 1150) ||| (Nat.shiftLeft 1 14290)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1150) ||| (Nat.shiftLeft 1 34115)), ((Nat.shiftLeft 1 7799) ||| (Nat.shiftLeft 1 34115)), ((Nat.shiftLeft 1 38379)), ((Nat.shiftLeft 1 38379)), 0, ((Nat.shiftLeft 1 28272)), ((Nat.shiftLeft 1 6571))], [⟨(some 0), 1185, 0, false, 1185⟩, ⟨(some 3), 4482, 12, false, 1362⟩, ⟨(some 6), 26472, 6, false, 2094⟩, ⟨(some 7), 6318, 9, false, 2303⟩, ⟨(some 8), 1247, 0, false, 1247⟩], 0x100400001002000400800000000000210000040400000002000000200024000002⟩, 0⟩,
  ⟨⟨1237, 0, []⟩, ⟨1237, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10657)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1184, 0, false, 1184⟩], 0x100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1239, 0, []⟩, ⟨1239, #v[0, 0, 0, ((Nat.shiftLeft 1 16517) ||| (Nat.shiftLeft 1 20391)), 0, 0, 0, ((Nat.shiftLeft 1 30750)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9955) ||| (Nat.shiftLeft 1 30393)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30750)), 0, 0, 0], [⟨(some 1), 15639, 11, false, 1187⟩, ⟨(some 8), 1242, 0, false, 1242⟩, ⟨(some 9), 32955, 1, false, 7142⟩], 0x400000000000000810000000000000000000800000000c0000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_42_checked : mhnbReplayRows12_42.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_42_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_42 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_42_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
