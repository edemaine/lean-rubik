module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_67 : List RawMixedReplayRow := [
  ⟨⟨2074, 0, []⟩, ⟨2074, #v[((Nat.shiftLeft 1 1840)), ((Nat.shiftLeft 1 11601)), 0, 0, 0, ((Nat.shiftLeft 1 30677)), ((Nat.shiftLeft 1 31901)), 0, 0, ((Nat.shiftLeft 1 21051) ||| (Nat.shiftLeft 1 32021)), 0, 0, 0, ((Nat.shiftLeft 1 16640)), 0, 0, ((Nat.shiftLeft 1 38833)), 0, 0, ((Nat.shiftLeft 1 30712)), ((Nat.shiftLeft 1 35715) ||| (Nat.shiftLeft 1 38833)), ((Nat.shiftLeft 1 31901)), ((Nat.shiftLeft 1 38833)), 0], [⟨(some 0), 1790, 10, true, 1147⟩, ⟨(some 1), 17190, 5, false, 2381⟩, ⟨(some 4), 4830, 10, false, 3020⟩, ⟨(some 7), 7084, 5, false, 1467⟩, ⟨(some 8), 3264, 9, false, 386⟩], 0x8012024000000000200000010000000000900000000080100000000010004⟩, 0⟩,
  ⟨⟨2075, 0, []⟩, ⟨2075, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4931) ||| (Nat.shiftLeft 1 16259)), 0, ((Nat.shiftLeft 1 30574)), 0, 0, ((Nat.shiftLeft 1 28260)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3200) ||| (Nat.shiftLeft 1 16259)), 0, 0, ((Nat.shiftLeft 1 27487)), 0, 0], [⟨(some 0), 1791, 10, true, 1139⟩, ⟨(some 1), 17191, 11, false, 6199⟩, ⟨(some 8), 3265, 0, true, 1105⟩, ⟨(some 9), 32383, 8, true, 5367⟩], 0x20000000080000000000000000000001000000000080040200000000000⟩, 0⟩,
  ⟨⟨2076, 0, []⟩, ⟨2076, #v[((Nat.shiftLeft 1 34812)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 883, 0, false, 883⟩], 0x8⟩, 0⟩,
  ⟨⟨2078, 0, []⟩, ⟨2078, #v[((Nat.shiftLeft 1 11659)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17085)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16180)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12913)), 0, ((Nat.shiftLeft 1 14929)), 0], [⟨(some 0), 1786, 14, false, 1215⟩, ⟨(some 1), 17201, 11, false, 6209⟩, ⟨(some 8), 3280, 0, true, 1408⟩, ⟨(some 9), 32393, 4, false, 6083⟩], 0x1000002000000000000000000800000000000000000080000000000000000002⟩, 0⟩,
  ⟨⟨2079, 0, []⟩, ⟨2079, #v[0, 0, ((Nat.shiftLeft 1 11576)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11576)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1787, 10, true, 947⟩], 0x10000000000000000000800000⟩, 0⟩,
  ⟨⟨2080, 0, []⟩, ⟨2080, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17463)), 0, ((Nat.shiftLeft 1 17463) ||| (Nat.shiftLeft 1 21923)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17463) ||| (Nat.shiftLeft 1 21923)), 0, 0, ((Nat.shiftLeft 1 18954) ||| (Nat.shiftLeft 1 21923)), ((Nat.shiftLeft 1 18159)), 0, 0, 0], [⟨(some 0), 1783, 10, true, 1195⟩, ⟨(some 1), 17199, 11, false, 6203⟩], 0x400c0000000200000000000000000000000040000100000000000000⟩, 0⟩,
  ⟨⟨2094, 0, []⟩, ⟨2094, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27385)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32001)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3906)), 0], [⟨(some 0), 1769, 10, true, 1413⟩, ⟨(some 8), 3262, 5, true, 954⟩], 0x8000000000000000000000000000400000000000000000100000000000000⟩, 0⟩,
  ⟨⟨2095, 0, []⟩, ⟨2095, #v[0, 0, ((Nat.shiftLeft 1 34306)), 0, 0, 0, ((Nat.shiftLeft 1 2979)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23331) ||| (Nat.shiftLeft 1 28750) ||| (Nat.shiftLeft 1 36504)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1768, 10, true, 928⟩, ⟨(some 2), 894, 5, true, 190⟩, ⟨(some 7), 7111, 0, false, 7111⟩, ⟨(some 8), 3263, 1, false, 1209⟩], 0x8400000000000000000000000000000080000000080000000⟩, 0⟩
]

private theorem mhnbReplayRows12_67_checked : mhnbReplayRows12_67.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_67_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_67 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_67_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
