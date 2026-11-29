module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_110 : List RawMixedReplayRow := [
  ⟨⟨6441, 0, []⟩, ⟨6441, #v[0, 0, 0, ((Nat.shiftLeft 1 8589)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27086) ||| (Nat.shiftLeft 1 39782)), 0, 0, ((Nat.shiftLeft 1 27086)), 0, ((Nat.shiftLeft 1 20108)), 0, ((Nat.shiftLeft 1 28308)), ((Nat.shiftLeft 1 8589)), ((Nat.shiftLeft 1 27086)), 0, ((Nat.shiftLeft 1 27086))], [⟨(some 0), 6060, 6, false, 789⟩, ⟨(some 1), 10762, 11, false, 2126⟩, ⟨(some 3), 9369, 13, false, 177⟩, ⟨(some 6), 21554, 4, false, 5372⟩, ⟨(some 8), 36085, 3, true, 1172⟩, ⟨(some 9), 7830, 5, false, 2331⟩], 0x400002000800080000800040000000202000000000000000000000010000000000⟩, 0⟩,
  ⟨⟨6442, 0, []⟩, ⟨6442, #v[0, 0, ((Nat.shiftLeft 1 33007)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33007)), 0, 0, 0, 0, 0], [⟨(some 2), 8865, 3, true, 6273⟩, ⟨(some 7), 26596, 4, false, 2840⟩], 0x4000000000000000000000000000000000000000000002000000⟩, 0⟩,
  ⟨⟨6443, 0, []⟩, ⟨6443, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38109)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25467)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 1415, 0, false, 1415⟩], 0x20000000000000000000002000000000000000⟩, 0⟩,
  ⟨⟨6447, 0, []⟩, ⟨6447, #v[0, 0, ((Nat.shiftLeft 1 1638)), 0, 0, 0, ((Nat.shiftLeft 1 1638) ||| (Nat.shiftLeft 1 27195) ||| (Nat.shiftLeft 1 27806)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9310)), ((Nat.shiftLeft 1 21874) ||| (Nat.shiftLeft 1 25052)), 0, 0, (decodePositions 4 0xd93c0709c07a080666), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6059, 0, false, 6059⟩, ⟨(some 1), 10774, 11, false, 2120⟩, ⟨(some 9), 7828, 5, false, 1827⟩], 0x80c00000006008000000000010100000000100000000⟩, 0⟩,
  ⟨⟨6449, 0, []⟩, ⟨6449, #v[0, 0, 0, ((Nat.shiftLeft 1 21170) ||| (Nat.shiftLeft 1 23330)), 0, ((Nat.shiftLeft 1 23330)), 0, ((Nat.shiftLeft 1 21170) ||| (Nat.shiftLeft 1 23330)), ((Nat.shiftLeft 1 21170)), 0, ((Nat.shiftLeft 1 23330)), 0, 0, ((Nat.shiftLeft 1 21170)), ((Nat.shiftLeft 1 23330)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23330)), ((Nat.shiftLeft 1 23330) ||| (Nat.shiftLeft 1 25931)), 0, ((Nat.shiftLeft 1 21170) ||| (Nat.shiftLeft 1 23330)), 0], [⟨(some 0), 6054, 9, true, 297⟩], 0x8000020040000000000000801000000008000020040000100000400000000⟩, 0⟩,
  ⟨⟨6452, 0, []⟩, ⟨6452, #v[0, 0, ((Nat.shiftLeft 1 17140)), ((Nat.shiftLeft 1 11821)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2509))], [⟨(some 0), 6048, 9, true, 291⟩, ⟨(some 2), 8873, 13, false, 8085⟩, ⟨(some 7), 26613, 14, false, 12929⟩], 0x10000000000000000000000000000000000000000000000000000000440000000⟩, 0⟩,
  ⟨⟨6454, 0, []⟩, ⟨6454, #v[((Nat.shiftLeft 1 12275)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8423)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21138)), 0, 0, ((Nat.shiftLeft 1 8423)), ((Nat.shiftLeft 1 8423)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8423)), 0, 0, ((Nat.shiftLeft 1 21138)), 0], [⟨(some 0), 6053, 0, false, 6053⟩, ⟨(some 8), 36095, 8, true, 6404⟩], 0x8000000040000000000000801000000008000000000000100000000000200⟩, 0⟩,
  ⟨⟨6455, 0, []⟩, ⟨6455, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24730)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1466)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9383, 13, false, 191⟩, ⟨(some 4), 7046, 9, false, 947⟩], 0x40000000000001000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_110_checked : mhnbReplayRows12_110.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_110_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_110 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_110_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
