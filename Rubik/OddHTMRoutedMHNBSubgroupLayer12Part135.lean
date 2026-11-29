module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_135 : List RawMixedReplayRow := [
  ⟨⟨11828, 0, []⟩, ⟨11828, #v[0, 0, 0, ((Nat.shiftLeft 1 32091) ||| (Nat.shiftLeft 1 39356)), ((Nat.shiftLeft 1 31560)), (decodePositions 4 0xfab614124269303c1c), ((Nat.shiftLeft 1 15968) ||| (Nat.shiftLeft 1 15973)), 0, ((Nat.shiftLeft 1 34275)), ((Nat.shiftLeft 1 17265)), ((Nat.shiftLeft 1 32091)), ((Nat.shiftLeft 1 15973)), ((Nat.shiftLeft 1 15973)), ((Nat.shiftLeft 1 20445) ||| (Nat.shiftLeft 1 32091)), ((Nat.shiftLeft 1 3273) ||| (Nat.shiftLeft 1 32091) ||| (Nat.shiftLeft 1 38117)), ((Nat.shiftLeft 1 15973) ||| (Nat.shiftLeft 1 21543)), ((Nat.shiftLeft 1 34275)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15968) ||| (Nat.shiftLeft 1 31560)), ((Nat.shiftLeft 1 30780) ||| (Nat.shiftLeft 1 34436)), 0], [⟨(some 1), 5349, 0, false, 5349⟩, ⟨(some 2), 31259, 3, false, 14087⟩, ⟨(some 4), 19743, 8, false, 14087⟩, ⟨(some 5), 11900, 11, false, 11564⟩, ⟨(some 7), 11564, 0, false, 11564⟩, ⟨(some 8), 13209, 1, true, 2073⟩, ⟨(some 9), 21671, 13, true, 2073⟩], 0x801000000000000000840180202400401001001000008032020084000000000⟩, 0⟩,
  ⟨⟨11829, 0, []⟩, ⟨11829, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 12621)), 0, ((Nat.shiftLeft 1 35900)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 12193, 3, false, 305⟩, ⟨(some 1), 5348, 0, false, 5348⟩], 0x80000400000000000⟩, 0⟩,
  ⟨⟨11849, 0, []⟩, ⟨11849, #v[0, ((Nat.shiftLeft 1 37654)), 0, ((Nat.shiftLeft 1 20362)), 0, ((Nat.shiftLeft 1 15100) ||| (Nat.shiftLeft 1 17949)), 0, ((Nat.shiftLeft 1 15100)), ((Nat.shiftLeft 1 35212)), 0, 0, 0, ((Nat.shiftLeft 1 29918)), ((Nat.shiftLeft 1 28489)), ((Nat.shiftLeft 1 28489)), 0, ((Nat.shiftLeft 1 28489)), 0, 0, ((Nat.shiftLeft 1 15100) ||| (Nat.shiftLeft 1 28489)), ((Nat.shiftLeft 1 10014)), ((Nat.shiftLeft 1 29918)), ((Nat.shiftLeft 1 15100)), 0], [⟨(some 2), 31301, 6, true, 6092⟩, ⟨(some 7), 11603, 8, false, 6664⟩], 0x20041000100000000800002004008000000000080100008400001000004000⟩, 0⟩,
  ⟨⟨11855, 0, []⟩, ⟨11855, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20562)), ((Nat.shiftLeft 1 12847) ||| (Nat.shiftLeft 1 24136)), 0, 0, 0, ((Nat.shiftLeft 1 22224)), ((Nat.shiftLeft 1 24136)), 0, 0, ((Nat.shiftLeft 1 558) ||| (Nat.shiftLeft 1 2049)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33734)), 0, 0, 0, 0], [⟨(some 0), 12172, 4, false, 1529⟩, ⟨(some 1), 5372, 0, false, 5372⟩, ⟨(some 8), 13278, 6, true, 2357⟩, ⟨(some 9), 21644, 13, false, 1292⟩], 0x8000000000000010000000000a000000000020140000000000000⟩, 0⟩,
  ⟨⟨11925, 0, []⟩, ⟨11925, #v[0, ((Nat.shiftLeft 1 7097) ||| (Nat.shiftLeft 1 26235)), 0, 0, ((Nat.shiftLeft 1 26235)), 0, ((Nat.shiftLeft 1 26235)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 5444, 0, false, 5444⟩, ⟨(some 2), 31349, 3, false, 14086⟩, ⟨(some 8), 13113, 9, true, 6275⟩], 0x100020000000104000⟩, 0⟩,
  ⟨⟨11970, 0, []⟩, ⟨11970, #v[0, ((Nat.shiftLeft 1 28760)), ((Nat.shiftLeft 1 13571)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3973)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 12050, 6, false, 1438⟩, ⟨(some 1), 5492, 11, true, 5396⟩], 0x100000000000000000000000000000000000000001001000⟩, 0⟩,
  ⟨⟨12209, 0, []⟩, ⟨12209, #v[0, ((Nat.shiftLeft 1 16277)), ((Nat.shiftLeft 1 16277) ||| (Nat.shiftLeft 1 31844)), 0, 0, 0, ((Nat.shiftLeft 1 9046) ||| (Nat.shiftLeft 1 31764)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31764)), 0, 0, 0, ((Nat.shiftLeft 1 27208) ||| (Nat.shiftLeft 1 31764)), 0, ((Nat.shiftLeft 1 31764)), ((Nat.shiftLeft 1 2855)), 0, ((Nat.shiftLeft 1 23031)), ((Nat.shiftLeft 1 16277) ||| (Nat.shiftLeft 1 31764)), ((Nat.shiftLeft 1 22429)), ((Nat.shiftLeft 1 31764))], [⟨(some 1), 5732, 0, true, 5348⟩, ⟨(some 2), 31196, 1, true, 6452⟩, ⟨(some 4), 20012, 13, true, 6452⟩, ⟨(some 5), 12214, 4, false, 6928⟩, ⟨(some 7), 12200, 12, false, 6928⟩], 0x8100220200001000400020800000000008000000000005000000000048010000⟩, 0⟩,
  ⟨⟨12316, 0, []⟩, ⟨12316, #v[0, (decodePositions 9 0x794e0b9641677c150d827d902f5e01a5802db005a8), (decodePositions 7 0x24db03b4a85cb20948c0fc301f7d01088), (decodePositions 4 0x396a05c280b7d0097a), (decodePositions 9 0x936c11108172c82cef84e5e04fb2095b80fcf005a8), 0, (decodePositions 6 0x4948065750b96410e88150d81f9e), (decodePositions 5 0x67e309a34095f80e5a816fa), ((Nat.shiftLeft 1 5882) ||| (Nat.shiftLeft 1 5898) ||| (Nat.shiftLeft 1 7934)), ((Nat.shiftLeft 1 1448) ||| (Nat.shiftLeft 1 10201) ||| (Nat.shiftLeft 1 37520)), ((Nat.shiftLeft 1 7349) ||| (Nat.shiftLeft 1 36432)), (decodePositions 4 0xe492195d4272f01cc5), (decodePositions 9 0x936c125201e5383bdd867e40caea172c80fcf017af), (decodePositions 4 0x11ca0186440c038161b), ((Nat.shiftLeft 1 2426) ||| (Nat.shiftLeft 1 7349)), ((Nat.shiftLeft 1 20062) ||| (Nat.shiftLeft 1 25973) ||| (Nat.shiftLeft 1 37740)), (decodePositions 5 0x8b5603970072d40b7d0161b), (decodePositions 4 0x1252009f640fcf005a8), ((Nat.shiftLeft 1 16122)), ((Nat.shiftLeft 1 3019) ||| (Nat.shiftLeft 1 5659) ||| (Nat.shiftLeft 1 24977)), ((Nat.shiftLeft 1 7210) ||| (Nat.shiftLeft 1 7349)), (decodePositions 4 0x1252009f640fcf005a8), (decodePositions 5 0x8e500c322072d409e580bcb), (decodePositions 5 0x92900ed2a0fbe813ec805a8)], [⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 3), 38044, 1, false, 2076⟩, ⟨(some 4), 17403, 9, true, 5854⟩, ⟨(some 5), 13276, 10, true, 5854⟩, ⟨(some 6), 10516, 2, false, 2076⟩, ⟨(some 7), 10882, 0, true, 5854⟩, ⟨(some 8), 12335, 6, false, 7408⟩, ⟨(some 9), 21400, 7, false, 7408⟩], 0x651c8004220400020047200a1101904383400a090120450220005388d08a2b4000⟩, 0⟩
]

private theorem mhnbReplayRows12_135_checked : mhnbReplayRows12_135.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_135_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_135 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_135_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
