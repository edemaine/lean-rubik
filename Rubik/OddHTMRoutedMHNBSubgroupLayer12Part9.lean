module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_9 : List RawMixedReplayRow := [
  ⟨⟨203, 0, []⟩, ⟨203, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3950)), 0, 0, ((Nat.shiftLeft 1 3950)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3950)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 183, 0, false, 183⟩], 0x1000000000000020000000100000000000000⟩, 0⟩,
  ⟨⟨210, 0, []⟩, ⟨210, #v[0, ((Nat.shiftLeft 1 11701)), 0, (decodePositions 4 0xb62606d980afc012b5), 0, 0, ((Nat.shiftLeft 1 11701)), 0, ((Nat.shiftLeft 1 13662)), ((Nat.shiftLeft 1 18486)), 0, 0, ((Nat.shiftLeft 1 11821)), ((Nat.shiftLeft 1 4789)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4789) ||| (Nat.shiftLeft 1 25338) ||| (Nat.shiftLeft 1 40214)), ((Nat.shiftLeft 1 11821))], [⟨(some 0), 170, 0, false, 170⟩, ⟨(some 3), 493, 2, false, 51⟩, ⟨(some 4), 709, 11, false, 197⟩, ⟨(some 6), 27570, 13, false, 7874⟩, ⟨(some 9), 30451, 2, false, 333⟩], 0x41208000000000000000000000001020000002000020000400000090400008000⟩, 0⟩,
  ⟨⟨214, 0, []⟩, ⟨214, #v[0, 0, 0, ((Nat.shiftLeft 1 17827)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17827)), 0, 0, 0], [⟨(some 2), 118, 7, false, 34⟩, ⟨(some 7), 8130, 13, false, 7418⟩], 0x1000000000000000000000000000000000000000000000001000000000⟩, 0⟩,
  ⟨⟨223, 0, []⟩, ⟨223, #v[0, 0, 0, ((Nat.shiftLeft 1 13384) ||| (Nat.shiftLeft 1 15532)), ((Nat.shiftLeft 1 7574)), ((Nat.shiftLeft 1 14935)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28288)), 0, ((Nat.shiftLeft 1 37225)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15532)), ((Nat.shiftLeft 1 14045))], [⟨(some 0), 160, 0, false, 160⟩, ⟨(some 1), 16063, 3, false, 5205⟩, ⟨(some 3), 559, 11, false, 223⟩, ⟨(some 8), 4799, 0, true, 1953⟩], 0x4010000000000000000000400002000000000000000000000800240800000000⟩, 0⟩,
  ⟨⟨225, 0, []⟩, ⟨225, #v[0, ((Nat.shiftLeft 1 4283)), ((Nat.shiftLeft 1 4839)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34380)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22117) ||| (Nat.shiftLeft 1 27583) ||| (Nat.shiftLeft 1 34107)), 0, ((Nat.shiftLeft 1 4283)), ((Nat.shiftLeft 1 4283) ||| (Nat.shiftLeft 1 22117)), 0, 0, ((Nat.shiftLeft 1 18767)), 0, ((Nat.shiftLeft 1 14191) ||| (Nat.shiftLeft 1 22117))], [⟨(some 0), 156, 12, false, 37⟩, ⟨(some 2), 10, 13, false, 3⟩, ⟨(some 4), 682, 0, true, 454⟩, ⟨(some 5), 22539, 15, false, 7015⟩, ⟨(some 8), 4796, 0, true, 1964⟩, ⟨(some 9), 30464, 11, true, 2362⟩], 0x440001000000110200000c8000000000000000000000100000000000080200000⟩, 0⟩,
  ⟨⟨288, 0, []⟩, ⟨288, #v[((Nat.shiftLeft 1 31603) ||| (Nat.shiftLeft 1 33217) ||| (Nat.shiftLeft 1 33781)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31603)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 692, 0, true, 308⟩, ⟨(some 1), 16128, 5, true, 308⟩, ⟨(some 8), 4560, 10, false, 738⟩], 0x20000000000000000000000000000000000000000000206⟩, 0⟩,
  ⟨⟨289, 0, []⟩, ⟨289, #v[0, ((Nat.shiftLeft 1 13067)), ((Nat.shiftLeft 1 8575) ||| (Nat.shiftLeft 1 13067) ||| (Nat.shiftLeft 1 16286)), 0, 0, ((Nat.shiftLeft 1 24353)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25035)), ((Nat.shiftLeft 1 8575)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32702) ||| (Nat.shiftLeft 1 33094)), 0, 0, 0, 0, 0], [⟨(some 0), 693, 0, true, 305⟩, ⟨(some 2), 302, 11, false, 298⟩, ⟨(some 3), 309, 0, false, 309⟩, ⟨(some 4), 298, 0, false, 298⟩, ⟨(some 5), 22711, 5, false, 5339⟩], 0x880000000000000002010000000000000000800000012804000⟩, 0⟩,
  ⟨⟨290, 0, []⟩, ⟨290, #v[0, (decodePositions 4 0xe5641805c0c7981843), (decodePositions 5 0x93560c02e10b280c7981843), 0, (decodePositions 4 0xf24c1798c216503d51), 0, (decodePositions 4 0xbd0e10b280c7981843), 0, 0, ((Nat.shiftLeft 1 6211) ||| (Nat.shiftLeft 1 6387)), 0, (decodePositions 7 0x24d584885872b20c02e10b280c7981843), ((Nat.shiftLeft 1 6211) ||| (Nat.shiftLeft 1 6387)), 0, 0, (decodePositions 4 0xe56410b280c7981843), 0, (decodePositions 4 0xe5641805c0c7981843), (decodePositions 6 0x300b85e87085940ab800c7981843), 0, 0, (decodePositions 5 0x72b209c7a10b280c7981843), 0, (decodePositions 4 0x126ac1cac8300b842ca)], [⟨(some 2), 304, 0, false, 304⟩, ⟨(some 4), 295, 0, false, 295⟩, ⟨(some 5), 22712, 9, true, 1187⟩, ⟨(some 7), 8312, 9, true, 1239⟩], 0xc0000940000005a0940000d0000000280d0000100000001a00006800018014000⟩, 0⟩
]

private theorem mhnbReplayRows12_9_checked : mhnbReplayRows12_9.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_9_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_9 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
