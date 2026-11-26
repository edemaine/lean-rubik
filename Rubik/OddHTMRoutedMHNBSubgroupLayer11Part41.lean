module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_41 : List RawMixedReplayRow := [
  ⟨⟨5201, 0, []⟩, ⟨5201, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4996)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 40000, 12, false, 8560⟩], 0x10000000000000000⟩, 0⟩,
  ⟨⟨5217, 0, []⟩, ⟨5217, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9456)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39969, 1, false, 3767⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5223, 0, []⟩, ⟨5223, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37715)), ((Nat.shiftLeft 1 9608) ||| (Nat.shiftLeft 1 37715)), 0, 0, 0, 0, 0], [⟨(some 0), 5243, 0, false, 5243⟩, ⟨(some 1), 11583, 3, false, 6760⟩, ⟨(some 9), 8821, 5, false, 6271⟩], 0x10080200000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5225, 0, []⟩, ⟨5225, #v[((Nat.shiftLeft 1 17876)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17876)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27987)), 0, 0, 0], [⟨(some 2), 5106, 14, false, 338⟩, ⟨(some 7), 25360, 2, false, 1829⟩], 0x80000000000000000000000000020000000000000000000000000100⟩, 0⟩,
  ⟨⟨5229, 0, []⟩, ⟨5229, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15697)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28903)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5704, 11, false, 5368⟩, ⟨(some 8), 39981, 15, false, 2699⟩], 0x40000000000000080000000000000000000000000000⟩, 0⟩,
  ⟨⟨5231, 0, []⟩, ⟨5231, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18950)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5702, 11, false, 5362⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨5243, 0, []⟩, ⟨5243, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35041)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 23237, 4, false, 5511⟩], 0x40000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5254, 0, []⟩, ⟨5254, #v[((Nat.shiftLeft 1 11081)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3054)), 0, 0], [⟨(some 0), 5213, 8, false, 1999⟩, ⟨(some 8), 40055, 3, false, 7785⟩], 0x10000000000000000000000000000000000000000000000000000000200⟩, 0⟩
]

private theorem mhnbReplayRows11_41_checked : mhnbReplayRows11_41.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_41_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_41 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_41_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
