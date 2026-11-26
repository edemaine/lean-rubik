module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_19 : List RawMixedReplayRow := [
  ⟨⟨11733, 0, []⟩, ⟨11733, #v[0, 0, 0, ((Nat.shiftLeft 1 26151)), 0, ((Nat.shiftLeft 1 25400)), 0, 0, 0, 0, ((Nat.shiftLeft 1 40250)), ((Nat.shiftLeft 1 31931)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 11689, 4, false, 1978⟩, ⟨(some 1), 5133, 7, false, 1978⟩, ⟨(some 8), 13643, 2, false, 7911⟩], 0x400008000000000000100000800000000⟩, 0⟩,
  ⟨⟨12208, 0, []⟩, ⟨12208, #v[0, 0, ((Nat.shiftLeft 1 17253)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39755)), 0, 0, ((Nat.shiftLeft 1 5371)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17253))], [⟨(some 3), 38896, 1, false, 400⟩, ⟨(some 6), 12192, 3, false, 400⟩], 0x100000000000000000000000000000010000000400000000000000000004000000⟩, 0⟩,
  ⟨⟨12316, 0, []⟩, ⟨12316, #v[0, 0, 0, ((Nat.shiftLeft 1 6144) ||| (Nat.shiftLeft 1 24569)), 0, 0, 0, ((Nat.shiftLeft 1 4677)), ((Nat.shiftLeft 1 6144) ||| (Nat.shiftLeft 1 33512)), ((Nat.shiftLeft 1 25225)), 0, 0, ((Nat.shiftLeft 1 14727)), 0, ((Nat.shiftLeft 1 24569)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19659) ||| (Nat.shiftLeft 1 24569) ||| (Nat.shiftLeft 1 29096)), ((Nat.shiftLeft 1 25225)), 0, ((Nat.shiftLeft 1 2016) ||| (Nat.shiftLeft 1 25225))], [⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 4), 17403, 9, true, 5854⟩, ⟨(some 5), 13276, 10, true, 5854⟩, ⟨(some 7), 10882, 0, true, 5854⟩, ⟨(some 8), 12335, 6, false, 7408⟩], 0x440000200280000000000000010000100000000101200100000000008000000000⟩, 0⟩,
  ⟨⟨12866, 0, []⟩, ⟨12866, #v[0, 0, 0, ((Nat.shiftLeft 1 15644) ||| (Nat.shiftLeft 1 24028)), 0, 0, ((Nat.shiftLeft 1 26197) ||| (Nat.shiftLeft 1 29957)), ((Nat.shiftLeft 1 26214) ||| (Nat.shiftLeft 1 26280)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1584) ||| (Nat.shiftLeft 1 13284) ||| (Nat.shiftLeft 1 26214)), 0, 0, ((Nat.shiftLeft 1 1013) ||| (Nat.shiftLeft 1 26280) ||| (Nat.shiftLeft 1 39468)), 0, ((Nat.shiftLeft 1 876)), 0, 0], [⟨(some 0), 14754, 12, false, 1138⟩, ⟨(some 1), 7898, 10, true, 7729⟩, ⟨(some 3), 37478, 13, false, 1891⟩, ⟨(some 4), 17804, 14, true, 9286⟩, ⟨(some 6), 10707, 11, false, 1891⟩, ⟨(some 8), 12585, 8, false, 6401⟩], 0x100001000000009000000000000000000000001208080000000800000000⟩, 0⟩,
  ⟨⟨13708, 0, []⟩, ⟨13708, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15015)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6738)), 0, 0, 0, 0], [⟨(some 0), 13079, 2, false, 8152⟩, ⟨(some 1), 8800, 4, false, 8152⟩], 0x40000000000000000000000010000000000000000000000000000⟩, 0⟩,
  ⟨⟨13727, 0, []⟩, ⟨13727, #v[0, ((Nat.shiftLeft 1 29969)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 8804, 1, true, 7412⟩], 0x2000⟩, 0⟩,
  ⟨⟨13746, 0, []⟩, ⟨13746, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16101)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 22867, 14, true, 7436⟩], 0x40000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨14128, 0, []⟩, ⟨14128, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31434)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 22709, 0, true, 6987⟩], 0x10000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_19_checked : mhnbReplayRows10_19.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_19_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_19 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
