module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_13 : List RawMixedReplayRow := [
  ⟨⟨342, 0, []⟩, ⟨342, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31593)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 22776, 5, true, 3385⟩], 0x20000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨347, 0, []⟩, ⟨347, #v[0, 0, 0, ((Nat.shiftLeft 1 1192)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8381, 4, true, 2001⟩], 0x20000000000⟩, 0⟩,
  ⟨⟨351, 0, []⟩, ⟨351, #v[0, ((Nat.shiftLeft 1 20740)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13653)), 0, ((Nat.shiftLeft 1 25857)), ((Nat.shiftLeft 1 13653)), 0, 0, ((Nat.shiftLeft 1 13653)), 0, 0, 0, 0], [⟨(some 2), 261, 11, false, 69⟩, ⟨(some 7), 8389, 11, true, 7107⟩], 0x2000000000820000004000000000000000000000000000000004000⟩, 0⟩,
  ⟨⟨356, 0, []⟩, ⟨356, #v[0, ((Nat.shiftLeft 1 26717)), 0, ((Nat.shiftLeft 1 19312)), 0, 0, ((Nat.shiftLeft 1 36959)), ((Nat.shiftLeft 1 28100)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19312)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28100)), ((Nat.shiftLeft 1 17712)), 0, 0, 0], [⟨(some 7), 8397, 11, true, 6929⟩, ⟨(some 8), 4665, 10, true, 1385⟩, ⟨(some 9), 30356, 7, true, 1374⟩], 0x1002000000000000000100000000000000002004000000040000200000⟩, 0⟩,
  ⟨⟨357, 0, []⟩, ⟨357, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22491) ||| (Nat.shiftLeft 1 25340)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30800)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24286)), ((Nat.shiftLeft 1 25343)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30800)), 0], [⟨(some 0), 625, 11, false, 433⟩, ⟨(some 1), 16197, 10, true, 6059⟩, ⟨(some 4), 334, 0, false, 334⟩, ⟨(some 8), 4664, 10, true, 901⟩], 0x10000000000000002040000000000000010000000000000000200000000000⟩, 0⟩,
  ⟨⟨385, 0, []⟩, ⟨385, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15806)), ((Nat.shiftLeft 1 35653)), 0, 0, 0, ((Nat.shiftLeft 1 5277) ||| (Nat.shiftLeft 1 38453)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 392, 0, true, 326⟩, ⟨(some 4), 406, 11, true, 326⟩, ⟨(some 8), 4471, 10, false, 3404⟩], 0x44000000000010080000000000000000000000000000⟩, 0⟩,
  ⟨⟨386, 0, []⟩, ⟨386, #v[((Nat.shiftLeft 1 1375) ||| (Nat.shiftLeft 1 28023) ||| (Nat.shiftLeft 1 28877)), ((Nat.shiftLeft 1 26098)), 0, ((Nat.shiftLeft 1 1375) ||| (Nat.shiftLeft 1 19493) ||| (Nat.shiftLeft 1 19512)), 0, ((Nat.shiftLeft 1 19512) ||| (Nat.shiftLeft 1 36951) ||| (Nat.shiftLeft 1 38823)), ((Nat.shiftLeft 1 39271)), ((Nat.shiftLeft 1 19493)), ((Nat.shiftLeft 1 1375) ||| (Nat.shiftLeft 1 12681)), 0, 0, 0, ((Nat.shiftLeft 1 26098)), ((Nat.shiftLeft 1 14140)), ((Nat.shiftLeft 1 14140) ||| (Nat.shiftLeft 1 25910) ||| (Nat.shiftLeft 1 31908)), ((Nat.shiftLeft 1 26098)), 0, ((Nat.shiftLeft 1 25763)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 594, 12, true, 145⟩, ⟨(some 2), 394, 0, true, 358⟩, ⟨(some 4), 403, 11, false, 387⟩, ⟨(some 5), 22616, 6, false, 1067⟩, ⟨(some 7), 8216, 9, true, 1257⟩], 0x400004048010008000000000420104001100004000004042⟩, 0⟩,
  ⟨⟨388, 0, []⟩, ⟨388, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11563) ||| (Nat.shiftLeft 1 19758)), 0, ((Nat.shiftLeft 1 19758)), 0, 0, ((Nat.shiftLeft 1 19758)), 0, 0, ((Nat.shiftLeft 1 19758)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 599, 11, true, 455⟩, ⟨(some 9), 30658, 2, false, 1988⟩], 0x1000000008000000040020100000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_13_checked : mhnbReplayRows12_13.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_13_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_13 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
