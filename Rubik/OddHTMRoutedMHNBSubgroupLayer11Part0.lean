module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_0 : List RawMixedReplayRow := [
  ⟨⟨1, 0, []⟩, ⟨1, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35380)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15841, 3, false, 140⟩], 0x40000000000000000000000⟩, 0⟩,
  ⟨⟨3, 0, []⟩, ⟨3, #v[((Nat.shiftLeft 1 576)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4371, 10, false, 47⟩], 0x200⟩, 0⟩,
  ⟨⟨7, 0, []⟩, ⟨7, #v[0, 0, 0, ((Nat.shiftLeft 1 10433) ||| (Nat.shiftLeft 1 22231) ||| (Nat.shiftLeft 1 29366)), 0, ((Nat.shiftLeft 1 29366)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29366)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10433) ||| (Nat.shiftLeft 1 29366)), 0, 0, 0, 0], [⟨(some 8), 4375, 7, true, 2996⟩, ⟨(some 9), 30487, 2, true, 2996⟩], 0x40000000000000001000000000000000000000100000c0000000000⟩, 0⟩,
  ⟨⟨20, 0, []⟩, ⟨20, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33073)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 7941, 1, true, 165⟩], 0x100000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨32, 0, []⟩, ⟨32, #v[((Nat.shiftLeft 1 30757)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 109, 0, true, 91⟩], 0x2⟩, 0⟩,
  ⟨⟨33, 0, []⟩, ⟨33, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25764)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4347, 7, false, 3629⟩], 0x2000000000000000000000000⟩, 0⟩,
  ⟨⟨36, 0, []⟩, ⟨36, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4805) ||| (Nat.shiftLeft 1 15309)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 624, 2, false, 432⟩], 0x100000000000000000000000⟩, 0⟩,
  ⟨⟨41, 0, []⟩, ⟨41, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13846)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25154))], [⟨(some 7), 7984, 13, false, 952⟩, ⟨(some 8), 4360, 7, true, 1467⟩], 0x200000000000000000000000000000000000800000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_0_checked : mhnbReplayRows11_0.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_0_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_0 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
