module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_5 : List RawMixedReplayRow := [
  ⟨⟨1359, 0, []⟩, ⟨1359, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1396)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 757, 0, false, 757⟩], 0x800000000000000000000000000000⟩, 0⟩,
  ⟨⟨1379, 0, []⟩, ⟨1379, #v[0, 0, 0, ((Nat.shiftLeft 1 3885)), 0, ((Nat.shiftLeft 1 37548)), 0, 0, 0, ((Nat.shiftLeft 1 32620)), 0, 0, ((Nat.shiftLeft 1 2616)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3885)), ((Nat.shiftLeft 1 36240)), 0, 0], [⟨(some 0), 1047, 10, true, 1043⟩, ⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩], 0x10400000000000000000000008000000100000000001000004000000000⟩, 0⟩,
  ⟨⟨1383, 0, []⟩, ⟨1383, #v[((Nat.shiftLeft 1 26104) ||| (Nat.shiftLeft 1 27898)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39160)), 0, 0, ((Nat.shiftLeft 1 27898)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27474) ||| (Nat.shiftLeft 1 39160)), 0, 0, 0], [⟨(some 2), 3790, 10, true, 3507⟩, ⟨(some 7), 6401, 0, false, 6401⟩], 0x1080000000000000000004000000020000000000000000000000000008⟩, 0⟩,
  ⟨⟨1386, 0, []⟩, ⟨1386, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38906)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38930)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13452)), 0, 0, ((Nat.shiftLeft 1 38906)), 0], [⟨(some 0), 1034, 0, false, 1034⟩, ⟨(some 3), 4388, 7, false, 2252⟩, ⟨(some 6), 26568, 4, false, 2252⟩], 0x200000000040000000000000008000000000000000000000800000000000000⟩, 0⟩,
  ⟨⟨1389, 0, []⟩, ⟨1389, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8691)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3784, 10, true, 2067⟩], 0x10000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1410, 0, []⟩, ⟨1410, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39573)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1010, 0, false, 1010⟩], 0x2000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1411, 0, []⟩, ⟨1411, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1153)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15052)), 0, 0, 0, 0], [⟨(some 4), 2004, 9, false, 1520⟩, ⟨(some 7), 6439, 8, false, 5385⟩], 0x2000000000000000000020000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1431, 0, []⟩, ⟨1431, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10607)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10607)), 0, ((Nat.shiftLeft 1 17124)), 0, 0], [⟨(some 0), 995, 0, false, 995⟩, ⟨(some 1), 15831, 11, false, 923⟩], 0x10000080000000000001000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_5_checked : mhnbReplayRows10_5.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_5_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_5 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
