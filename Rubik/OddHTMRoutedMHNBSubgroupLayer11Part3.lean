module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_3 : List RawMixedReplayRow := [
  ⟨⟨145, 0, []⟩, ⟨145, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 35714)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15985, 3, false, 2301⟩], 0x400000000000⟩, 0⟩,
  ⟨⟨150, 0, []⟩, ⟨150, #v[((Nat.shiftLeft 1 9218)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 233, 11, true, 165⟩], 0x2⟩, 0⟩,
  ⟨⟨151, 0, []⟩, ⟨151, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35993)), 0, 0, ((Nat.shiftLeft 1 35993)), 0, 0, 0, 0], [⟨(some 2), 32, 0, false, 32⟩, ⟨(some 7), 8089, 8, true, 3023⟩], 0x100000010000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨155, 0, []⟩, ⟨155, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35921))], [⟨(some 8), 4709, 0, true, 3387⟩], 0x400000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨160, 0, []⟩, ⟨160, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36473)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8105, 13, false, 5997⟩], 0x20000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨161, 0, []⟩, ⟨161, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9641)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39761)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39761)), 0, ((Nat.shiftLeft 1 39761)), 0], [⟨(some 3), 506, 0, true, 386⟩, ⟨(some 6), 27521, 13, false, 7173⟩], 0x200000800000000000000004000000000000000000200000000000000000000⟩, 0⟩,
  ⟨⟨162, 0, []⟩, ⟨162, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 84)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16166)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 16002, 3, false, 981⟩, ⟨(some 8), 4726, 10, false, 2541⟩], 0x200000000000000000000000000000000020000000000000⟩, 0⟩,
  ⟨⟨165, 0, []⟩, ⟨165, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30325)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 217, 0, false, 217⟩], 0x80000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_3_checked : mhnbReplayRows11_3.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_3_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_3 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
