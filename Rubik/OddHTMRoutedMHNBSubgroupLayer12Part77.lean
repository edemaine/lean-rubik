module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_77 : List RawMixedReplayRow := [
  ⟨⟨2695, 0, []⟩, ⟨2695, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19036)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 5545, 12, true, 3385⟩], 0x1000000000000000000000000⟩, 0⟩,
  ⟨⟨2699, 0, []⟩, ⟨2699, #v[((Nat.shiftLeft 1 28003)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17818, 14, false, 5229⟩], 0x4⟩, 0⟩,
  ⟨⟨2711, 0, []⟩, ⟨2711, #v[0, 0, ((Nat.shiftLeft 1 5541)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5541) ||| (Nat.shiftLeft 1 12753)), ((Nat.shiftLeft 1 23732)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24760)), 0, 0, 0], [⟨(some 0), 4756, 10, false, 454⟩, ⟨(some 8), 2645, 15, true, 2094⟩, ⟨(some 9), 31508, 2, true, 6421⟩], 0x20000000000000000000000000802000000000000000000100000000⟩, 0⟩,
  ⟨⟨2718, 0, []⟩, ⟨2718, #v[(decodePositions 8 0x12620209484069870f90ca0e159a0231801566), (decodePositions 4 0x1036a204fc37b581b7a), (decodePositions 4 0x1036a1c504191e00553), ((Nat.shiftLeft 1 13982) ||| (Nat.shiftLeft 1 31183) ||| (Nat.shiftLeft 1 32979)), ((Nat.shiftLeft 1 28523) ||| (Nat.shiftLeft 1 33205)), (decodePositions 12 0x11fa221e244129080d30f39e182d82b3404b0107c6e0acbc0b028035e), (decodePositions 4 0x1036a204fc1a8a00646), 0, (decodePositions 5 0x8252101a61e73c33e585668), (decodePositions 5 0x84ed1036a204fc3d6e802f3), (decodePositions 7 0x209484069865070c7cc15e5023180254c), ((Nat.shiftLeft 1 28993) ||| (Nat.shiftLeft 1 33205) ||| (Nat.shiftLeft 1 38157)), ((Nat.shiftLeft 1 33205)), (decodePositions 7 0x21e244069879cf0acd012c0415978035e), (decodePositions 4 0x104a42034c3283853b3), ((Nat.shiftLeft 1 1363) ||| (Nat.shiftLeft 1 28993) ||| (Nat.shiftLeft 1 33205)), 0, (decodePositions 6 0x4d8c08b4d1036a1e07c277a00af6), (decodePositions 4 0x12a1a206d438a08323c), (decodePositions 8 0x11fa22094840aa865070acd0118c0159780fb4), (decodePositions 9 0x8789104a42034c3ce7870f90ca0e182d82b340254c), (decodePositions 6 0x4d8c08b4d109da206d43d6e83d6a), (decodePositions 6 0x4988067cb0ca0e15e50231802a33), (decodePositions 5 0x9b18109da206d4409f87add)], [⟨(some 0), 4745, 10, false, 1895⟩, ⟨(some 1), 17792, 6, false, 1895⟩, ⟨(some 2), 2839, 10, true, 2359⟩, ⟨(some 3), 2382, 0, false, 2382⟩, ⟨(some 4), 2167, 13, false, 79⟩, ⟨(some 5), 23598, 6, true, 2359⟩, ⟨(some 6), 25758, 9, false, 2382⟩, ⟨(some 7), 5592, 3, false, 79⟩, ⟨(some 9), 31472, 9, false, 2729⟩], 0x1007a0090780f005a090001280e0bc0021082a0080a80000403c0063402584a178⟩, 0⟩,
  ⟨⟨2719, 0, []⟩, ⟨2719, #v[0, 0, 0, ((Nat.shiftLeft 1 253)), 0, 0, 0, ((Nat.shiftLeft 1 253)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 253) ||| (Nat.shiftLeft 1 38700)), ((Nat.shiftLeft 1 253)), 0, ((Nat.shiftLeft 1 253)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 253)), 0], [⟨(some 3), 2383, 0, false, 2383⟩, ⟨(some 4), 2166, 13, false, 73⟩], 0x40000000000000002000008008000000000000000400000000004000000000⟩, 0⟩,
  ⟨⟨2722, 0, []⟩, ⟨2722, #v[0, ((Nat.shiftLeft 1 36192)), 0, 0, ((Nat.shiftLeft 1 11326)), 0, 0, 0, ((Nat.shiftLeft 1 5509)), 0, 0, ((Nat.shiftLeft 1 11326) ||| (Nat.shiftLeft 1 30530)), ((Nat.shiftLeft 1 8018)), 0, 0, ((Nat.shiftLeft 1 25231)), 0, 0, ((Nat.shiftLeft 1 25231)), 0, 0, ((Nat.shiftLeft 1 8018) ||| (Nat.shiftLeft 1 34166)), 0, ((Nat.shiftLeft 1 36192))], [⟨(some 1), 17795, 7, false, 6111⟩, ⟨(some 7), 5596, 8, true, 1927⟩, ⟨(some 8), 2726, 9, false, 1232⟩, ⟨(some 9), 31475, 8, false, 7149⟩], 0x400001020000000100000000800000004808000001000000000040000000100000⟩, 0⟩,
  ⟨⟨2723, 0, []⟩, ⟨2723, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19538)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2168, 13, true, 43⟩], 0x200000000000000000000000⟩, 0⟩,
  ⟨⟨2728, 0, []⟩, ⟨2728, #v[0, ((Nat.shiftLeft 1 35259)), ((Nat.shiftLeft 1 27896)), 0, 0, ((Nat.shiftLeft 1 34219)), 0, 0, 0, ((Nat.shiftLeft 1 35259)), 0, ((Nat.shiftLeft 1 10103) ||| (Nat.shiftLeft 1 10239)), 0, 0, ((Nat.shiftLeft 1 34219)), 0, 0, 0, ((Nat.shiftLeft 1 10410)), 0, 0, ((Nat.shiftLeft 1 10103) ||| (Nat.shiftLeft 1 38131)), ((Nat.shiftLeft 1 7908)), 0], [⟨(some 2), 2853, 10, false, 1365⟩, ⟨(some 3), 2392, 10, false, 1947⟩, ⟨(some 4), 2181, 13, true, 45⟩, ⟨(some 5), 23608, 12, true, 5793⟩, ⟨(some 6), 25768, 2, false, 1947⟩, ⟨(some 9), 31468, 9, false, 13709⟩], 0x200200000010000000000020000000040000100000000000800000002010000⟩, 0⟩
]

private theorem mhnbReplayRows12_77_checked : mhnbReplayRows12_77.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_77_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_77 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_77_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
