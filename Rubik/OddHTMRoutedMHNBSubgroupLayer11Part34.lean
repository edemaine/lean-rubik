module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_34 : List RawMixedReplayRow := [
  ⟨⟨2357, 0, []⟩, ⟨2357, #v[((Nat.shiftLeft 1 6507)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9156)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4510, 10, false, 2663⟩, ⟨(some 8), 2614, 0, false, 2614⟩], 0x100000000000000000000000000000000000002⟩, 0⟩,
  ⟨⟨2359, 0, []⟩, ⟨2359, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12666)), 0, 0, 0], [⟨(some 5), 23239, 10, false, 7783⟩], 0x400000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2373, 0, []⟩, ⟨2373, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 502)), 0, 0], [⟨(some 8), 2593, 0, false, 2593⟩], 0x1000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2378, 0, []⟩, ⟨2378, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4998)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 23258, 4, true, 5359⟩], 0x20000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2381, 0, []⟩, ⟨2381, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22346)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16695)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16695)), 0, 0], [⟨(some 1), 17519, 9, false, 6305⟩, ⟨(some 8), 2563, 0, true, 1885⟩], 0x1000000000000000040000000000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨2382, 0, []⟩, ⟨2382, #v[((Nat.shiftLeft 1 32928) ||| (Nat.shiftLeft 1 35751)), 0, ((Nat.shiftLeft 1 27642)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 822)), 0, ((Nat.shiftLeft 1 6159)), 0, 0, ((Nat.shiftLeft 1 21350) ||| (Nat.shiftLeft 1 32928)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12446) ||| (Nat.shiftLeft 1 21350) ||| (Nat.shiftLeft 1 35751)), ((Nat.shiftLeft 1 32928) ||| (Nat.shiftLeft 1 35751)), 0, 0, 0], [⟨(some 0), 4481, 10, false, 1991⟩, ⟨(some 1), 17506, 14, false, 1991⟩], 0x20040000000000000800000008000010000000000000000001000002⟩, 0⟩,
  ⟨⟨2384, 0, []⟩, ⟨2384, #v[0, 0, 0, ((Nat.shiftLeft 1 1497)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1497)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4477, 12, false, 1357⟩], 0x200000000000000000000000000000000000400000000⟩, 0⟩,
  ⟨⟨2387, 0, []⟩, ⟨2387, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24521)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37729)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37365))], [⟨(some 3), 2723, 0, false, 2723⟩, ⟨(some 4), 2840, 0, false, 2840⟩, ⟨(some 5), 23267, 4, true, 6273⟩], 0x80000000000000800000000000000000000000000000000000800000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_34_checked : mhnbReplayRows11_34.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_34_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_34 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_34_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
