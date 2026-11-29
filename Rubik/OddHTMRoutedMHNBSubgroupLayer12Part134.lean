module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_134 : List RawMixedReplayRow := [
  ⟨⟨11608, 0, []⟩, ⟨11608, #v[0, 0, ((Nat.shiftLeft 1 1200) ||| (Nat.shiftLeft 1 4914) ||| (Nat.shiftLeft 1 12956)), 0, 0, 0, 0, 0, 0, (decodePositions 13 0x834f0f26e1e0f03b2c076550e3ee1c330383b03d04067440c8140619804b0), 0, ((Nat.shiftLeft 1 4914)), 0, 0, 0, ((Nat.shiftLeft 1 2675) ||| (Nat.shiftLeft 1 13571)), 0, (decodePositions 7 0x1e4dc38fb86f7608e460f4101a2980a73), 0, 0, 0, (decodePositions 10 0x41a78788b0ecaa1c7dc2c258292a0266e04cc8061d00072), 0, (decodePositions 8 0x1069e1d954271584723071a604b38061d004b0)], [⟨(some 0), 11575, 5, true, 5224⟩, ⟨(some 1), 5248, 11, true, 5224⟩, ⟨(some 8), 13051, 2, true, 5224⟩, ⟨(some 9), 22108, 14, true, 5224⟩], 0x40c0030300000000303000c0000000000004003030000000000000000080800000⟩, 0⟩,
  ⟨⟨11657, 0, []⟩, ⟨11657, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38884)), 0, ((Nat.shiftLeft 1 21405) ||| (Nat.shiftLeft 1 35339)), 0, 0, ((Nat.shiftLeft 1 38884)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22125)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 11646, 5, true, 137⟩, ⟨(some 1), 5057, 1, true, 137⟩, ⟨(some 9), 21797, 4, false, 5345⟩], 0x200000000000000000000010000010080000200000000000⟩, 0⟩,
  ⟨⟨11660, 0, []⟩, ⟨11660, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39624)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 39473, 5, false, 16149⟩], 0x1000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨11661, 0, []⟩, ⟨11661, #v[0, ((Nat.shiftLeft 1 36167) ||| (Nat.shiftLeft 1 36285)), 0, ((Nat.shiftLeft 1 16098)), 0, ((Nat.shiftLeft 1 33435)), ((Nat.shiftLeft 1 23910)), 0, ((Nat.shiftLeft 1 29307)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16098) ||| (Nat.shiftLeft 1 29307) ||| (Nat.shiftLeft 1 29396)), ((Nat.shiftLeft 1 16098)), ((Nat.shiftLeft 1 36285)), ((Nat.shiftLeft 1 29396)), ((Nat.shiftLeft 1 6405) ||| (Nat.shiftLeft 1 36167)), 0, ((Nat.shiftLeft 1 15882)), 0, 0, ((Nat.shiftLeft 1 16098) ||| (Nat.shiftLeft 1 29396)), 0], [⟨(some 2), 31048, 9, false, 11564⟩, ⟨(some 3), 39472, 5, false, 11828⟩, ⟨(some 6), 11828, 0, false, 11828⟩, ⟨(some 7), 11900, 11, false, 11564⟩, ⟨(some 8), 13664, 12, true, 7912⟩, ⟨(some 9), 21814, 4, true, 7912⟩], 0x60000000200010810002004044000000000000080010000400010000048000⟩, 0⟩,
  ⟨⟨11684, 0, []⟩, ⟨11684, #v[((Nat.shiftLeft 1 5416)), ((Nat.shiftLeft 1 19342)), 0, 0, ((Nat.shiftLeft 1 12458)), 0, ((Nat.shiftLeft 1 3232)), ((Nat.shiftLeft 1 34821)), 0, 0, ((Nat.shiftLeft 1 12907)), 0, 0, ((Nat.shiftLeft 1 32342)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3232)), ((Nat.shiftLeft 1 14811)), ((Nat.shiftLeft 1 5416)), 0, ((Nat.shiftLeft 1 12907) ||| (Nat.shiftLeft 1 14811)), 0], [⟨(some 0), 11736, 8, false, 41⟩, ⟨(some 9), 21743, 1, false, 5865⟩], 0x1008000020050000000000000200000001000000000050000000200000200002⟩, 0⟩,
  ⟨⟨11685, 0, []⟩, ⟨11685, #v[0, ((Nat.shiftLeft 1 14230) ||| (Nat.shiftLeft 1 17016)), ((Nat.shiftLeft 1 17016)), ((Nat.shiftLeft 1 39618)), ((Nat.shiftLeft 1 9238) ||| (Nat.shiftLeft 1 27278)), 0, ((Nat.shiftLeft 1 16528) ||| (Nat.shiftLeft 1 17016)), ((Nat.shiftLeft 1 39253)), ((Nat.shiftLeft 1 34583)), ((Nat.shiftLeft 1 9238) ||| (Nat.shiftLeft 1 13304) ||| (Nat.shiftLeft 1 27278)), (decodePositions 4 0x1227c21cac2d3401ef2), ((Nat.shiftLeft 1 6216) ||| (Nat.shiftLeft 1 9238) ||| (Nat.shiftLeft 1 10694)), 0, 0, 0, (decodePositions 4 0x6f2c0cfe014e301848), ((Nat.shiftLeft 1 7922) ||| (Nat.shiftLeft 1 26019)), (decodePositions 5 0x4278081200de5819fc029c6), ((Nat.shiftLeft 1 17016) ||| (Nat.shiftLeft 1 39622)), ((Nat.shiftLeft 1 21629) ||| (Nat.shiftLeft 1 34603)), 0, (decodePositions 4 0x6f2c0a718120b01848), 0, ((Nat.shiftLeft 1 10694) ||| (Nat.shiftLeft 1 14230))], [⟨(some 1), 5085, 13, true, 2301⟩, ⟨(some 2), 30988, 3, false, 13746⟩, ⟨(some 4), 20080, 8, false, 14012⟩, ⟨(some 5), 11589, 0, false, 11589⟩, ⟨(some 7), 11948, 11, false, 11684⟩, ⟨(some 8), 13593, 15, true, 7913⟩, ⟨(some 9), 21742, 5, true, 1282⟩], 0x8000124000009400346002c000000000641011300084000200022040040084000⟩, 0⟩,
  ⟨⟨11708, 0, []⟩, ⟨11708, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 18373)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31293)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 11712, 3, false, 65⟩, ⟨(some 8), 13569, 1, true, 2097⟩], 0x10000000000000000000000000000000000000200000000000⟩, 0⟩,
  ⟨⟨11732, 0, []⟩, ⟨11732, #v[0, 0, 0, ((Nat.shiftLeft 1 11456)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8551)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23293) ||| (Nat.shiftLeft 1 29600)), 0, 0, ((Nat.shiftLeft 1 23508) ||| (Nat.shiftLeft 1 35821)), ((Nat.shiftLeft 1 11456)), ((Nat.shiftLeft 1 1115)), 0, ((Nat.shiftLeft 1 5210)), ((Nat.shiftLeft 1 17174))], [⟨(some 0), 11688, 5, true, 65⟩, ⟨(some 2), 31076, 6, true, 8946⟩, ⟨(some 4), 20153, 1, false, 6045⟩, ⟨(some 5), 11614, 3, false, 5800⟩, ⟨(some 6), 11851, 12, true, 1005⟩], 0x80100000020800800000009000000000000000000800000000000004000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_134_checked : mhnbReplayRows12_134.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_134_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_134 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_134_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
