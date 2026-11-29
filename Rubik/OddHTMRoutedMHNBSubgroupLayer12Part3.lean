module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_3 : List RawMixedReplayRow := [
  ⟨⟨65, 0, []⟩, ⟨65, #v[((Nat.shiftLeft 1 5918)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9897)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38697)), 0, ((Nat.shiftLeft 1 4033)), ((Nat.shiftLeft 1 38842)), ((Nat.shiftLeft 1 30125)), 0, 0], [⟨(some 0), 78, 0, false, 78⟩, ⟨(some 2), 546, 11, false, 338⟩, ⟨(some 4), 177, 0, false, 177⟩, ⟨(some 5), 22360, 13, false, 2008⟩, ⟨(some 8), 4337, 13, false, 69⟩], 0x10400400000400000000000000000000040000000000000000000000200⟩, 0⟩,
  ⟨⟨66, 0, []⟩, ⟨66, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34604)), 0, 0, 0, ((Nat.shiftLeft 1 36366)), 0], [⟨(some 4), 185, 0, false, 185⟩, ⟨(some 5), 22366, 7, false, 185⟩], 0x80000000001000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨68, 0, []⟩, ⟨68, #v[(decodePositions 4 0xf3981900c23b7810b3), 0, 0, 0, 0, (decodePositions 4 0xf3981900c23b7810b3), 0, (decodePositions 4 0xf3981900c23b7810b3), (decodePositions 4 0xf3981900c23b7810b3), 0, ((Nat.shiftLeft 1 4275) ||| (Nat.shiftLeft 1 31180)), 0, 0, (decodePositions 4 0xf3981900c23b7810b3), ((Nat.shiftLeft 1 18287) ||| (Nat.shiftLeft 1 25603)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25603)), ((Nat.shiftLeft 1 25603) ||| (Nat.shiftLeft 1 31180)), 0, (decodePositions 4 0xf3981900c23b7810b3), 0], [⟨(some 3), 666, 11, true, 290⟩], 0x40000100200000000000004008000000040000100200000800000000000010⟩, 0⟩,
  ⟨⟨69, 0, []⟩, ⟨69, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32503)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4341, 13, false, 65⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨73, 0, []⟩, ⟨73, #v[((Nat.shiftLeft 1 25418) ||| (Nat.shiftLeft 1 30363)), 0, 0, ((Nat.shiftLeft 1 38712)), ((Nat.shiftLeft 1 15768)), ((Nat.shiftLeft 1 25418) ||| (Nat.shiftLeft 1 30363)), 0, 0, ((Nat.shiftLeft 1 383) ||| (Nat.shiftLeft 1 30363)), 0, ((Nat.shiftLeft 1 30363)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20843)), 0, 0, 0, 0], [⟨(some 8), 4395, 10, false, 45⟩, ⟨(some 9), 30553, 12, false, 188⟩], 0x4000000000000000000000000800006000000010040080000000200⟩, 0⟩,
  ⟨⟨76, 0, []⟩, ⟨76, #v[((Nat.shiftLeft 1 7082)), 0, 0, ((Nat.shiftLeft 1 7082)), 0, ((Nat.shiftLeft 1 7082) ||| (Nat.shiftLeft 1 12017)), 0, 0, ((Nat.shiftLeft 1 7082) ||| (Nat.shiftLeft 1 12017) ||| (Nat.shiftLeft 1 26338)), 0, ((Nat.shiftLeft 1 2625)), 0, 0, ((Nat.shiftLeft 1 3268) ||| (Nat.shiftLeft 1 7082)), ((Nat.shiftLeft 1 7082)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3268) ||| (Nat.shiftLeft 1 7082)), 0, ((Nat.shiftLeft 1 7082)), 0], [⟨(some 3), 604, 4, true, 36⟩, ⟨(some 6), 27436, 7, true, 2596⟩], 0x40000900000000000000004008000000040000800000000800002000000010⟩, 0⟩,
  ⟨⟨78, 0, []⟩, ⟨78, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35186)), 0, 0, ((Nat.shiftLeft 1 25837)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37370))], [⟨(some 0), 65, 0, false, 65⟩, ⟨(some 1), 15918, 9, true, 2300⟩, ⟨(some 6), 27438, 6, false, 2353⟩], 0x8000000000000000000000000000000000000010000002000000000000000000⟩, 0⟩,
  ⟨⟨79, 0, []⟩, ⟨79, #v[0, ((Nat.shiftLeft 1 33637) ||| (Nat.shiftLeft 1 40243)), ((Nat.shiftLeft 1 2700) ||| (Nat.shiftLeft 1 40243)), 0, ((Nat.shiftLeft 1 21607) ||| (Nat.shiftLeft 1 23897)), 0, ((Nat.shiftLeft 1 40243)), 0, 0, ((Nat.shiftLeft 1 2700) ||| (Nat.shiftLeft 1 28765) ||| (Nat.shiftLeft 1 40243)), 0, 0, ((Nat.shiftLeft 1 12835) ||| (Nat.shiftLeft 1 29684)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23897) ||| (Nat.shiftLeft 1 28765) ||| (Nat.shiftLeft 1 30325)), 0, ((Nat.shiftLeft 1 30697))], [⟨(some 0), 64, 0, false, 64⟩, ⟨(some 1), 15919, 8, false, 5204⟩, ⟨(some 8), 4407, 13, false, 2219⟩, ⟨(some 9), 30559, 11, true, 1231⟩], 0x800000010000000000000000000000402000001030000000100000600081002000⟩, 0⟩
]

private theorem mhnbReplayRows12_3_checked : mhnbReplayRows12_3.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_3_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_3 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
