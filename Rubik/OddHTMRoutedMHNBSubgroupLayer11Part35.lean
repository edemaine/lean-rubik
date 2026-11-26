module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_35 : List RawMixedReplayRow := [
  ⟨⟨2521, 0, []⟩, ⟨2521, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 2773)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2773)), 0, 0, 0, ((Nat.shiftLeft 1 2773)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2570, 9, true, 1158⟩], 0x1000000000010000000000000000000800000000000⟩, 0⟩,
  ⟨⟨2575, 0, []⟩, ⟨2575, #v[0, 0, ((Nat.shiftLeft 1 39158)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 2630, 10, false, 1855⟩], 0x4000000⟩, 0⟩,
  ⟨⟨2587, 0, []⟩, ⟨2587, #v[0, 0, ((Nat.shiftLeft 1 39538)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13016)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39138)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2604, 0, false, 2604⟩, ⟨(some 3), 2624, 10, false, 1111⟩, ⟨(some 7), 5327, 11, false, 5217⟩], 0x20000000000000000000080000000000000004000000⟩, 0⟩,
  ⟨⟨2588, 0, []⟩, ⟨2588, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15329)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15329))], [⟨(some 4), 2533, 15, false, 1348⟩, ⟨(some 5), 23468, 1, false, 6356⟩], 0x80000000000000000000000000000020000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2595, 0, []⟩, ⟨2595, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26371)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19438)), 0, 0], [⟨(some 0), 4867, 10, true, 2156⟩, ⟨(some 9), 31401, 5, false, 6417⟩], 0x10000000000000000000000400000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2596, 0, []⟩, ⟨2596, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33244)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33244)), 0, 0, 0, 0], [⟨(some 4), 2571, 0, true, 2381⟩], 0x400000000000000000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨2604, 0, []⟩, ⟨2604, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31421)), ((Nat.shiftLeft 1 19014)), ((Nat.shiftLeft 1 31424)), 0, ((Nat.shiftLeft 1 18850) ||| (Nat.shiftLeft 1 19014)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4069))], [⟨(some 0), 4857, 10, false, 3767⟩, ⟨(some 1), 17726, 6, false, 2361⟩, ⟨(some 8), 2361, 0, false, 2361⟩, ⟨(some 9), 31406, 9, false, 3767⟩], 0x400000000000000000000000000000402000010010020000000000000000000000⟩, 0⟩,
  ⟨⟨2614, 0, []⟩, ⟨2614, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28496))], [⟨(some 1), 17730, 0, false, 17730⟩], 0x8000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_35_checked : mhnbReplayRows11_35.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_35_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_35 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_35_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
