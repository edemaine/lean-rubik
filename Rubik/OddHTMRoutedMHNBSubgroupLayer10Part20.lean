module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_20 : List RawMixedReplayRow := [
  ⟨⟨15860, 0, []⟩, ⟨15860, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24002)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24002)), 0, 0, 0, 0], [⟨(some 5), 16005, 6, false, 13979⟩], 0x800000000000000000000000100000000000000000000000000000⟩, 0⟩,
  ⟨⟨16148, 0, []⟩, ⟨16148, #v[0, ((Nat.shiftLeft 1 27494)), 0, 0, ((Nat.shiftLeft 1 35464)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20148)), 0, 0, 0, ((Nat.shiftLeft 1 20148)), ((Nat.shiftLeft 1 4626)), 0], [⟨(some 0), 16512, 3, false, 308⟩, ⟨(some 2), 13979, 0, false, 13979⟩, ⟨(some 9), 17346, 7, false, 308⟩], 0x22000000000020000000000000000000000000000000000000200000001000⟩, 0⟩,
  ⟨⟨16532, 0, []⟩, ⟨16532, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17381) ||| (Nat.shiftLeft 1 31328)), 0, 0], [⟨(some 8), 26010, 8, false, 17882⟩], 0x1000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨17730, 0, []⟩, ⟨17730, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22586)), 0, 0, 0, 0], [⟨(some 2), 12716, 15, false, 6416⟩], 0x100000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨17882, 0, []⟩, ⟨17882, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 6 0x4d6406f9005f6e0be1c04ea0080f), 0, 0, 0, ((Nat.shiftLeft 1 37195)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 5 0x7c7a0df201926008f40080f)], [⟨(some 0), 19698, 12, false, 1386⟩, ⟨(some 1), 2780, 10, false, 1386⟩, ⟨(some 8), 27668, 1, false, 16532⟩], 0x40c000000000000000000000000001000000001030000000000000000000000000⟩, 0⟩,
  ⟨⟨19098, 0, []⟩, ⟨19098, #v[0, ((Nat.shiftLeft 1 25759)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25759)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25759)), 0, ((Nat.shiftLeft 1 25759))], [⟨(some 3), 32122, 2, false, 11828⟩, ⟨(some 6), 18907, 7, false, 11828⟩], 0x20000400000000000000000000000010000000000000000000000000000040000⟩, 0⟩,
  ⟨⟨19244, 0, []⟩, ⟨19244, #v[0, ((Nat.shiftLeft 1 7071)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1183)), 0, 0, 0, ((Nat.shiftLeft 1 7071)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 3644, 0, true, 2996⟩, ⟨(some 9), 16703, 1, false, 5889⟩], 0x800000000800000000000000000000000000002000⟩, 0⟩,
  ⟨⟨19361, 0, []⟩, ⟨19361, #v[0, 0, 0, ((Nat.shiftLeft 1 30415)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 31709, 7, true, 1120⟩], 0x2000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_20_checked : mhnbReplayRows10_20.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_20_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_20 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_20_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
