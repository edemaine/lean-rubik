module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_2 : List RawMixedReplayRow := [
  ⟨⟨738, 0, []⟩, ⟨738, #v[0, 0, 0, ((Nat.shiftLeft 1 15556)), 0, ((Nat.shiftLeft 1 31858)), 0, 0, ((Nat.shiftLeft 1 31858)), 0, ((Nat.shiftLeft 1 15556)), 0, 0, ((Nat.shiftLeft 1 31858)), ((Nat.shiftLeft 1 15556)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15556)), 0, 0, ((Nat.shiftLeft 1 31858)), 0], [⟨(some 3), 5010, 10, false, 1050⟩, ⟨(some 6), 26178, 14, false, 1050⟩, ⟨(some 8), 1386, 0, false, 1386⟩], 0x200000004000000000000080040000000800000100000000800040000000000⟩, 0⟩,
  ⟨⟨878, 0, []⟩, ⟨878, #v[((Nat.shiftLeft 1 17929)), 0, ((Nat.shiftLeft 1 23360)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2165) ||| (Nat.shiftLeft 1 21066)), 0, 0, ((Nat.shiftLeft 1 28483)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 946, 0, false, 946⟩, ⟨(some 9), 32534, 9, false, 1303⟩], 0x100000100000000000000000000000000000000000800400⟩, 0⟩,
  ⟨⟨883, 0, []⟩, ⟨883, #v[((Nat.shiftLeft 1 3157)), 0, 0, ((Nat.shiftLeft 1 21345)), 0, ((Nat.shiftLeft 1 17100) ||| (Nat.shiftLeft 1 27822)), 0, ((Nat.shiftLeft 1 15712) ||| (Nat.shiftLeft 1 25458)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1979)), 0, (decodePositions 6 0x47e8063fd0a6c212f68091700249), ((Nat.shiftLeft 1 2177) ||| (Nat.shiftLeft 1 11835)), ((Nat.shiftLeft 1 12155)), 0, (decodePositions 6 0x4397857dd0576605d3408650044e), ((Nat.shiftLeft 1 17027)), ((Nat.shiftLeft 1 3157) ||| (Nat.shiftLeft 1 11109) ||| (Nat.shiftLeft 1 40163)), 0, 0, 0], [⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩, ⟨(some 3), 4837, 10, false, 883⟩, ⟨(some 6), 26059, 1, true, 5854⟩, ⟨(some 8), 1111, 0, false, 1111⟩, ⟨(some 9), 32539, 3, false, 1111⟩], 0x20098080020040401800010000000000000080004200000400000002⟩, 0⟩,
  ⟨⟨946, 0, []⟩, ⟨946, #v[((Nat.shiftLeft 1 26267) ||| (Nat.shiftLeft 1 28367)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1537) ||| (Nat.shiftLeft 1 31259)), 0, ((Nat.shiftLeft 1 28367)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35112) ||| (Nat.shiftLeft 1 35120)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4402)), 0, 0, (decodePositions 4 0x984612e0025a60403b), 0, (decodePositions 4 0x108161e86c261180601), ((Nat.shiftLeft 1 9092))], [⟨(some 1), 15346, 5, false, 878⟩, ⟨(some 2), 3609, 13, false, 33⟩, ⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 4), 2121, 0, false, 2121⟩, ⟨(some 6), 26142, 14, false, 3094⟩, ⟨(some 8), 1138, 0, false, 1138⟩, ⟨(some 9), 32622, 1, true, 7729⟩], 0x8a00000180000020000000000000400000000000000400010800000000000018⟩, 0⟩,
  ⟨⟨952, 0, []⟩, ⟨952, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36205))], [⟨(some 1), 15352, 11, false, 1288⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1010, 0, []⟩, ⟨1010, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35157))], [⟨(some 2), 3904, 10, true, 867⟩], 0x10000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1034, 0, []⟩, ⟨1034, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33006)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1709, 10, true, 1312⟩], 0x80000000000000000000000000000⟩, 0⟩,
  ⟨⟨1038, 0, []⟩, ⟨1038, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27856)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3944, 10, true, 871⟩], 0x200000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_2_checked : mhnbReplayRows10_2.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_2_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_2 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
