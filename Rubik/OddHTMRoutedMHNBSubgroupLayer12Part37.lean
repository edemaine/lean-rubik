module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_37 : List RawMixedReplayRow := [
  ⟨⟨1147, 0, []⟩, ⟨1147, #v[((Nat.shiftLeft 1 1645)), ((Nat.shiftLeft 1 9040) ||| (Nat.shiftLeft 1 18701)), 0, ((Nat.shiftLeft 1 28067)), 0, ((Nat.shiftLeft 1 2872) ||| (Nat.shiftLeft 1 33986)), ((Nat.shiftLeft 1 9040)), 0, 0, ((Nat.shiftLeft 1 9040)), ((Nat.shiftLeft 1 2515)), ((Nat.shiftLeft 1 9040) ||| (Nat.shiftLeft 1 18428)), ((Nat.shiftLeft 1 18428)), 0, ((Nat.shiftLeft 1 25642) ||| (Nat.shiftLeft 1 31691) ||| (Nat.shiftLeft 1 33247)), 0, ((Nat.shiftLeft 1 2872) ||| (Nat.shiftLeft 1 23093) ||| (Nat.shiftLeft 1 33247)), ((Nat.shiftLeft 1 2742)), ((Nat.shiftLeft 1 9040) ||| (Nat.shiftLeft 1 18428)), 0, ((Nat.shiftLeft 1 33247)), ((Nat.shiftLeft 1 9040) ||| (Nat.shiftLeft 1 18428)), ((Nat.shiftLeft 1 33240) ||| (Nat.shiftLeft 1 33247)), ((Nat.shiftLeft 1 9040))], [⟨(some 0), 1275, 4, true, 185⟩, ⟨(some 1), 15547, 11, false, 867⟩, ⟨(some 2), 4044, 6, false, 1836⟩, ⟨(some 3), 4784, 10, false, 1147⟩, ⟨(some 6), 26327, 5, true, 6213⟩, ⟨(some 7), 6067, 0, false, 6067⟩], 0x20420081000002000100c0000380001002002040000000200060000080000c004⟩, 0⟩,
  ⟨⟨1148, 0, []⟩, ⟨1148, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18875) ||| (Nat.shiftLeft 1 28183)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18875)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1272, 3, false, 91⟩, ⟨(some 1), 15548, 11, false, 884⟩], 0x800000000000000000080000000000000000000⟩, 0⟩,
  ⟨⟨1158, 0, []⟩, ⟨1158, #v[0, ((Nat.shiftLeft 1 18990)), 0, 0, ((Nat.shiftLeft 1 25360)), 0, ((Nat.shiftLeft 1 13340) ||| (Nat.shiftLeft 1 30329)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3874)), ((Nat.shiftLeft 1 3698) ||| (Nat.shiftLeft 1 18990)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf52617b74251703a6e)], [⟨(some 0), 1265, 0, false, 1265⟩, ⟨(some 3), 4702, 15, true, 1362⟩, ⟨(some 4), 1855, 0, false, 1855⟩, ⟨(some 5), 20952, 6, false, 2209⟩], 0xc4000000000000000000000000000012080000000000001000004000000001000⟩, 0⟩,
  ⟨⟨1159, 0, []⟩, ⟨1159, #v[((Nat.shiftLeft 1 8982)), 0, ((Nat.shiftLeft 1 28839) ||| (Nat.shiftLeft 1 31669)), ((Nat.shiftLeft 1 8982)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34479)), 0, ((Nat.shiftLeft 1 18965)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10282)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1264, 0, false, 1264⟩, ⟨(some 1), 15559, 11, false, 1351⟩, ⟨(some 2), 4071, 10, false, 2607⟩, ⟨(some 3), 4703, 15, true, 1354⟩, ⟨(some 6), 26353, 4, true, 2095⟩, ⟨(some 8), 934, 0, false, 934⟩], 0x20000000000000000040000800000000000001001800008⟩, 0⟩,
  ⟨⟨1160, 0, []⟩, ⟨1160, #v[0, 0, ((Nat.shiftLeft 1 27242)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29981)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4068, 10, true, 1825⟩, ⟨(some 5), 20954, 6, true, 1009⟩], 0x40000000000000000010000000⟩, 0⟩,
  ⟨⟨1161, 0, []⟩, ⟨1161, #v[0, ((Nat.shiftLeft 1 6993)), 0, 0, ((Nat.shiftLeft 1 13658) ||| (Nat.shiftLeft 1 21960)), 0, ((Nat.shiftLeft 1 14681)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14681)), ((Nat.shiftLeft 1 6993) ||| (Nat.shiftLeft 1 13658)), 0, 0, 0, ((Nat.shiftLeft 1 284)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11770)), 0, ((Nat.shiftLeft 1 11770))], [⟨(some 0), 1260, 6, false, 782⟩, ⟨(some 1), 15561, 11, false, 1367⟩, ⟨(some 3), 4700, 15, true, 1350⟩, ⟨(some 8), 930, 3, false, 763⟩, ⟨(some 9), 32835, 5, false, 7856⟩], 0x400001000000000000001000000000006800000000000010000040400000001000⟩, 0⟩,
  ⟨⟨1164, 0, []⟩, ⟨1164, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28293)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28293)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4064, 10, false, 1135⟩], 0x10000000000000200000000000000000⟩, 0⟩,
  ⟨⟨1165, 0, []⟩, ⟨1165, #v[0, 0, 0, ((Nat.shiftLeft 1 19274)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3007)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30564)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 1866, 5, true, 754⟩, ⟨(some 5), 20967, 5, false, 6932⟩], 0x2000000000000000000000200000000000000004000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_37_checked : mhnbReplayRows12_37.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_37_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_37 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_37_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
