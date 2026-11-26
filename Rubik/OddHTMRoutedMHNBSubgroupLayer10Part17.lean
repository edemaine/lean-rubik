module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_17 : List RawMixedReplayRow := [
  ⟨⟨7783, 0, []⟩, ⟨7783, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19331)), 0, 0, 0], [⟨(some 9), 5865, 0, false, 5865⟩], 0x4000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7785, 0, []⟩, ⟨7785, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6573)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 3465, 10, false, 2361⟩], 0x40000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7907, 0, []⟩, ⟨7907, #v[0, 0, ((Nat.shiftLeft 1 23005)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10307)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2315) ||| (Nat.shiftLeft 1 2889)), 0, 0], [⟨(some 1), 12875, 8, false, 7911⟩, ⟨(some 8), 37705, 3, true, 2587⟩, ⟨(some 9), 6390, 5, true, 2587⟩], 0x3000000000000000000000000004000000000000000000000000001000000⟩, 0⟩,
  ⟨⟨7912, 0, []⟩, ⟨7912, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2777))], [⟨(some 3), 7317, 7, false, 1235⟩], 0x20000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7913, 0, []⟩, ⟨7913, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19750)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7412, 0, false, 7412⟩], 0x200000000000000000⟩, 0⟩,
  ⟨⟨8156, 0, []⟩, ⟨8156, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x133c823b2445ff846f1), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9332)), 0, ((Nat.shiftLeft 1 16307)), 0, 0], [⟨(some 0), 8784, 6, true, 2996⟩, ⟨(some 1), 13065, 6, true, 7408⟩, ⟨(some 8), 37089, 1, false, 13727⟩], 0x1000000040000000000000000006000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8204, 0, []⟩, ⟨8204, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8230)), 0], [⟨(some 2), 8249, 2, false, 7169⟩], 0x20000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8254, 0, []⟩, ⟨8254, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21865)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 37046, 2, false, 14309⟩], 0x400000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_17_checked : mhnbReplayRows10_17.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_17_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_17 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
