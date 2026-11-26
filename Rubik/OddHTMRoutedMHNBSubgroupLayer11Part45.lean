module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_45 : List RawMixedReplayRow := [
  ⟨⟨5488, 0, []⟩, ⟨5488, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11093)), 0, 0, 0, 0, 0], [⟨(some 9), 9089, 11, true, 6237⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5489, 0, []⟩, ⟨5489, #v[0, 0, 0, ((Nat.shiftLeft 1 24085)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23430)), 0, 0, 0, 0, 0], [⟨(some 2), 5506, 5, false, 1015⟩, ⟨(some 3), 5413, 15, true, 3388⟩], 0x400000000000000000000000000000000000000001000000000⟩, 0⟩,
  ⟨⟨5491, 0, []⟩, ⟨5491, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32994)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 23375, 4, true, 7115⟩], 0x200000000000000000000000000000⟩, 0⟩,
  ⟨⟨5494, 0, []⟩, ⟨5494, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19810)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5406, 5, true, 145⟩], 0x4000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5511, 0, []⟩, ⟨5511, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8926)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2640) ||| (Nat.shiftLeft 1 8926)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5423, 1, true, 3023⟩, ⟨(some 4), 5479, 0, true, 5383⟩, ⟨(some 5), 2509, 0, true, 1411⟩], 0x2800000000000000000000400000000000000000000000⟩, 0⟩,
  ⟨⟨5519, 0, []⟩, ⟨5519, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2391)), 0, ((Nat.shiftLeft 1 34075)), 0], [⟨(some 7), 25555, 2, false, 2381⟩], 0x400001000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5623, 0, []⟩, ⟨5623, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6112)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6112)), 0, 0, 0, 0, 0], [⟨(some 2), 5647, 1, false, 2287⟩], 0x200000000000000000000000040000000000000000000000000⟩, 0⟩,
  ⟨⟨5787, 0, []⟩, ⟨5787, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31727)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5875, 3, true, 2002⟩], 0x4000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_45_checked : mhnbReplayRows11_45.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_45_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_45 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_45_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
