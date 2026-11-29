module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_88 : List RawMixedReplayRow := [
  ⟨⟨5372, 0, []⟩, ⟨5372, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5524)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33937)), ((Nat.shiftLeft 1 5524)), ((Nat.shiftLeft 1 33937)), 0, 0, ((Nat.shiftLeft 1 5524)), 0, 0, 0], [⟨(some 0), 5688, 5, false, 2209⟩, ⟨(some 1), 11855, 0, false, 11855⟩], 0x40000000100400400000000000000000040000000000000000000000⟩, 0⟩,
  ⟨⟨5373, 0, []⟩, ⟨5373, #v[((Nat.shiftLeft 1 22016)), 0, 0, ((Nat.shiftLeft 1 22016)), 0, ((Nat.shiftLeft 1 22016) ||| (Nat.shiftLeft 1 23873)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39241)), 0, 0, 0, ((Nat.shiftLeft 1 22016)), 0, 0, 0], [⟨(some 4), 5320, 11, false, 5224⟩, ⟨(some 5), 2612, 10, true, 2372⟩], 0x200000000002000000000000000000000000000002000008000000040⟩, 0⟩,
  ⟨⟨5374, 0, []⟩, ⟨5374, #v[0, 0, 0, ((Nat.shiftLeft 1 29015)), 0, ((Nat.shiftLeft 1 29015)), 0, 0, ((Nat.shiftLeft 1 29015)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22287)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5284, 14, false, 828⟩, ⟨(some 6), 23490, 2, false, 9270⟩, ⟨(some 7), 25650, 11, true, 2066⟩], 0x80000000000000800000000800010000000000⟩, 0⟩,
  ⟨⟨5375, 0, []⟩, ⟨5375, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17636)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5318, 9, false, 991⟩], 0x2000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5383, 0, []⟩, ⟨5383, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30808) ||| (Nat.shiftLeft 1 36127)), ((Nat.shiftLeft 1 30808)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11867, 12, false, 7049⟩, ⟨(some 2), 5288, 6, false, 344⟩], 0x1006000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5390, 0, []⟩, ⟨5390, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34233)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11344)), 0, 0, 0, 0, 0, 0], [⟨(some 9), 8750, 13, false, 3043⟩], 0x20000000000000000000000000008000000000000000000000⟩, 0⟩,
  ⟨⟨5391, 0, []⟩, ⟨5391, #v[0, ((Nat.shiftLeft 1 25750)), 0, ((Nat.shiftLeft 1 14683)), 0, ((Nat.shiftLeft 1 14683) ||| (Nat.shiftLeft 1 15399)), 0, 0, 0, ((Nat.shiftLeft 1 4202)), 0, 0, ((Nat.shiftLeft 1 25750)), (decodePositions 5 0x6ad50c3c01518c11f181afe), 0, ((Nat.shiftLeft 1 33925)), ((Nat.shiftLeft 1 15610) ||| (Nat.shiftLeft 1 25056) ||| (Nat.shiftLeft 1 25743)), ((Nat.shiftLeft 1 11079)), 0, ((Nat.shiftLeft 1 1458) ||| (Nat.shiftLeft 1 6910) ||| (Nat.shiftLeft 1 25056)), 0, 0, 0, ((Nat.shiftLeft 1 11079) ||| (Nat.shiftLeft 1 25750))], [⟨(some 0), 5675, 11, false, 5487⟩, ⟨(some 1), 11872, 12, false, 6617⟩, ⟨(some 8), 39950, 6, false, 6944⟩, ⟨(some 9), 8751, 7, false, 2723⟩], 0x8000000004040000240600400303004000000010000000010100040000002000⟩, 0⟩,
  ⟨⟨5396, 0, []⟩, ⟨5396, #v[0, 0, 0, ((Nat.shiftLeft 1 20247)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20247)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22518)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20247)), 0], [⟨(some 0), 5664, 5, false, 2521⟩, ⟨(some 3), 5318, 9, false, 991⟩], 0x8000000000000000000000008000000000000020000000000000400000000⟩, 0⟩
]

private theorem mhnbReplayRows12_88_checked : mhnbReplayRows12_88.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_88_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_88 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_88_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
