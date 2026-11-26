module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_9 : List RawMixedReplayRow := [
  ⟨⟨2248, 0, []⟩, ⟨2248, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 34440)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17608, 7, true, 7408⟩], 0x400000000000⟩, 0⟩,
  ⟨⟨2252, 0, []⟩, ⟨2252, #v[0, 0, 0, ((Nat.shiftLeft 1 25876) ||| (Nat.shiftLeft 1 34812)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17612, 0, false, 17612⟩], 0x800000000⟩, 0⟩,
  ⟨⟨2361, 0, []⟩, ⟨2361, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1819) ||| (Nat.shiftLeft 1 13780)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4500, 10, true, 1820⟩, ⟨(some 8), 2604, 0, false, 2604⟩], 0x10100000000000000⟩, 0⟩,
  ⟨⟨2587, 0, []⟩, ⟨2587, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35237)), 0, 0, 0, 0, 0, 0], [⟨(some 9), 31367, 8, false, 19833⟩], 0x20000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2614, 0, []⟩, ⟨2614, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29162)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17730, 0, false, 17730⟩], 0x20000000000000000000000000⟩, 0⟩,
  ⟨⟨2638, 0, []⟩, ⟨2638, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 176)), 0, 0, 0, ((Nat.shiftLeft 1 23244)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2527, 10, false, 1182⟩, ⟨(some 8), 2314, 0, true, 2158⟩], 0x100000000000040000000000000000000000000⟩, 0⟩,
  ⟨⟨2996, 0, []⟩, ⟨2996, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15121)), ((Nat.shiftLeft 1 25585)), 0, ((Nat.shiftLeft 1 32014)), 0, 0, ((Nat.shiftLeft 1 4321)), 0, 0, ((Nat.shiftLeft 1 13077)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3624, 0, false, 3624⟩, ⟨(some 1), 18476, 2, false, 9535⟩, ⟨(some 8), 1449, 0, false, 1449⟩, ⟨(some 9), 33476, 2, false, 7412⟩], 0x40000000001000000010002000040000000000000000000⟩, 0⟩,
  ⟨⟨3378, 0, []⟩, ⟨3378, #v[0, ((Nat.shiftLeft 1 19490) ||| (Nat.shiftLeft 1 30700) ||| (Nat.shiftLeft 1 37069)), ((Nat.shiftLeft 1 30700) ||| (Nat.shiftLeft 1 34446)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x10b701fa7420e98114e), 0, 0, 0, 0, 0], [⟨(some 0), 3962, 4, false, 150⟩, ⟨(some 1), 18500, 2, false, 8929⟩, ⟨(some 8), 1978, 0, false, 1978⟩], 0x180000000000000000000000000000000000000000080900000⟩, 0⟩
]

private theorem mhnbReplayRows10_9_checked : mhnbReplayRows10_9.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_9_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_9 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_9_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
