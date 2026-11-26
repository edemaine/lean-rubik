module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_11 : List RawMixedReplayRow := [
  ⟨⟨5372, 0, []⟩, ⟨5372, #v[((Nat.shiftLeft 1 29937)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 8732, 13, false, 884⟩], 0x400⟩, 0⟩,
  ⟨⟨5378, 0, []⟩, ⟨5378, #v[0, 0, 0, ((Nat.shiftLeft 1 5995)), 0, ((Nat.shiftLeft 1 34720)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5995)), 0, 0, ((Nat.shiftLeft 1 1536) ||| (Nat.shiftLeft 1 25206)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29096)), 0, 0, 0, 0], [⟨(some 1), 11876, 6, true, 6797⟩, ⟨(some 8), 39939, 0, true, 6797⟩, ⟨(some 9), 8738, 8, true, 1182⟩], 0x4000000000000000102000000010000000000010000080000000000⟩, 0⟩,
  ⟨⟨5392, 0, []⟩, ⟨5392, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39993)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5302, 5, true, 985⟩], 0x20000000000000000000000000000⟩, 0⟩,
  ⟨⟨5425, 0, []⟩, ⟨5425, #v[0, 0, ((Nat.shiftLeft 1 5672)), 0, ((Nat.shiftLeft 1 5672)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5672) ||| (Nat.shiftLeft 1 16377)), 0, 0, ((Nat.shiftLeft 1 16377)), 0, 0, ((Nat.shiftLeft 1 5672)), 0, 0, 0, 0, 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 9), 9055, 0, false, 9055⟩], 0x10000000080000000002000000000000000000000200100000000⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 15523)), ((Nat.shiftLeft 1 11444)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11563))], [⟨(some 0), 5622, 0, false, 5622⟩, ⟨(some 6), 23344, 2, false, 6611⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x100000000000000000000000000000000000000000000000020000200000000000⟩, 0⟩,
  ⟨⟨5488, 0, []⟩, ⟨5488, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38709)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5575, 11, false, 5383⟩], 0x20000000000000000000000⟩, 0⟩,
  ⟨⟨5490, 0, []⟩, ⟨5490, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31444)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31444)), 0, 0, 0, 0], [⟨(some 4), 5461, 11, false, 5189⟩], 0x400000000000000000000000000000000000001000000000000000⟩, 0⟩,
  ⟨⟨5821, 0, []⟩, ⟨5821, #v[0, 0, ((Nat.shiftLeft 1 34082)), 0, ((Nat.shiftLeft 1 7507)), ((Nat.shiftLeft 1 16833) ||| (Nat.shiftLeft 1 39715)), 0, 0, 0, ((Nat.shiftLeft 1 30582)), ((Nat.shiftLeft 1 39715)), 0, ((Nat.shiftLeft 1 20673)), 0, ((Nat.shiftLeft 1 6460) ||| (Nat.shiftLeft 1 16833)), ((Nat.shiftLeft 1 59) ||| (Nat.shiftLeft 1 7507) ||| (Nat.shiftLeft 1 25751)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7507)), ((Nat.shiftLeft 1 6460) ||| (Nat.shiftLeft 1 32601)), 0], [⟨(some 1), 10261, 2, true, 1312⟩, ⟨(some 2), 9188, 11, true, 7124⟩, ⟨(some 4), 6658, 5, false, 999⟩, ⟨(some 5), 999, 0, false, 999⟩, ⟨(some 7), 25959, 9, true, 7124⟩, ⟨(some 8), 36613, 1, true, 1138⟩], 0xa0100000000000000008811000004000400100000000000602000080000000⟩, 0⟩
]

private theorem mhnbReplayRows10_11_checked : mhnbReplayRows10_11.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_11_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_11 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
