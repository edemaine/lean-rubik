module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_40 : List RawMixedReplayRow := [
  ⟨⟨3985, 0, []⟩, ⟨3985, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4900)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8967, 11, true, 6159⟩], 0x80000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3988, 0, []⟩, ⟨3988, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28301)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28301)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6751)), 0, 0, ((Nat.shiftLeft 1 1942) ||| (Nat.shiftLeft 1 6751)), 0], [⟨(some 4), 1124, 0, false, 1124⟩, ⟨(some 5), 24299, 4, true, 6213⟩, ⟨(some 6), 29248, 1, false, 11968⟩], 0x80000000800000000000000040000000000000001000000000000000000000⟩, 0⟩,
  ⟨⟨4224, 0, []⟩, ⟨4224, #v[0, ((Nat.shiftLeft 1 33696) ||| (Nat.shiftLeft 1 38701)), 0, 0, ((Nat.shiftLeft 1 1610) ||| (Nat.shiftLeft 1 33696)), 0, ((Nat.shiftLeft 1 14614) ||| (Nat.shiftLeft 1 33696)), 0, 0, (decodePositions 4 0x10740185bc246c01eca), 0, 0, ((Nat.shiftLeft 1 11798)), 0, ((Nat.shiftLeft 1 35661)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39651)), 0, 0, 0, ((Nat.shiftLeft 1 24943))], [⟨(some 0), 3236, 10, true, 1375⟩, ⟨(some 1), 19345, 12, true, 1375⟩, ⟨(some 8), 4111, 0, true, 1375⟩, ⟨(some 9), 34554, 3, true, 1375⟩], 0x800000000008000000000000080000400000003010000008100060000000101000⟩, 0⟩,
  ⟨⟨5167, 0, []⟩, ⟨5167, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20186)), 0, 0, 0, ((Nat.shiftLeft 1 20186)), 0, 0], [⟨(some 0), 5176, 0, false, 5176⟩, ⟨(some 1), 11527, 3, false, 5176⟩], 0x10000000000200000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5177, 0, []⟩, ⟨5177, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36271)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27019)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5660, 1, false, 2300⟩, ⟨(some 7), 25336, 2, false, 1948⟩], 0x10000000000000000004000000000000000000⟩, 0⟩,
  ⟨⟨5180, 0, []⟩, ⟨5180, #v[0, 0, 0, ((Nat.shiftLeft 1 12844)), ((Nat.shiftLeft 1 18407)), ((Nat.shiftLeft 1 12844)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4044) ||| (Nat.shiftLeft 1 40152)), 0, 0, 0, ((Nat.shiftLeft 1 37874)), 0, ((Nat.shiftLeft 1 1010) ||| (Nat.shiftLeft 1 2422) ||| (Nat.shiftLeft 1 4044)), 0, ((Nat.shiftLeft 1 37626) ||| (Nat.shiftLeft 1 37890)), 0, 0], [⟨(some 1), 11540, 0, false, 11540⟩, ⟨(some 8), 40028, 0, true, 7412⟩, ⟨(some 9), 8804, 1, true, 7412⟩], 0x100000c080020000000000300000000000000000000010020040000000000⟩, 0⟩,
  ⟨⟨5187, 0, []⟩, ⟨5187, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 86) ||| (Nat.shiftLeft 1 22067)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31599) ||| (Nat.shiftLeft 1 31712)), 0, 0, 0, 0], [⟨(some 0), 5275, 3, true, 1999⟩, ⟨(some 1), 11547, 9, true, 5800⟩, ⟨(some 9), 8763, 8, true, 1855⟩], 0x8040000000000000000000000000000000000000300000000000000⟩, 0⟩,
  ⟨⟨5195, 0, []⟩, ⟨5195, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24829)), ((Nat.shiftLeft 1 31322)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19848)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20082))], [⟨(some 0), 5271, 0, false, 5271⟩, ⟨(some 2), 5070, 9, true, 145⟩, ⟨(some 3), 5553, 11, false, 5519⟩, ⟨(some 7), 25373, 11, true, 955⟩], 0x20000000000000000000000040000000000000000080040000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_40_checked : mhnbReplayRows11_40.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_40_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_40 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_40_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
