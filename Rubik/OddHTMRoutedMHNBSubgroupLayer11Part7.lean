module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_7 : List RawMixedReplayRow := [
  ⟨⟨347, 0, []⟩, ⟨347, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38628)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 246, 11, true, 30⟩], 0x2000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨356, 0, []⟩, ⟨356, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25545)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25545)), 0, 0, 0, 0], [⟨(some 2), 245, 11, false, 61⟩], 0x100000000000000000000000000000080000000000000000000000⟩, 0⟩,
  ⟨⟨358, 0, []⟩, ⟨358, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20510)), 0, 0, ((Nat.shiftLeft 1 20464)), 0, 0], [⟨(some 8), 4662, 10, true, 1093⟩, ⟨(some 9), 30358, 7, false, 754⟩], 0x1000000010000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨384, 0, []⟩, ⟨384, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1767)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 400, 0, false, 400⟩], 0x800000000000000⟩, 0⟩,
  ⟨⟨386, 0, []⟩, ⟨386, #v[((Nat.shiftLeft 1 22542) ||| (Nat.shiftLeft 1 22644)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9678)), ((Nat.shiftLeft 1 25963)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22644)), 0, 0, ((Nat.shiftLeft 1 22644) ||| (Nat.shiftLeft 1 28440)), 0, 0, ((Nat.shiftLeft 1 9678)), ((Nat.shiftLeft 1 9678)), 0, 0, 0], [⟨(some 2), 394, 0, true, 358⟩, ⟨(some 7), 8216, 9, true, 1257⟩, ⟨(some 8), 4472, 10, false, 3452⟩], 0x1002000000000800000004000000000002000100000000000000000008⟩, 0⟩,
  ⟨⟨387, 0, []⟩, ⟨387, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33244)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33244)), 0, ((Nat.shiftLeft 1 15910)), ((Nat.shiftLeft 1 19971)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35810)), 0, 0, 0], [⟨(some 0), 595, 12, true, 157⟩, ⟨(some 8), 4473, 10, false, 3407⟩], 0x20000000000000000001002000800000000000010000000000000000⟩, 0⟩,
  ⟨⟨389, 0, []⟩, ⟨389, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 35602)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30659, 2, false, 1965⟩], 0x40000000000000⟩, 0⟩,
  ⟨⟨400, 0, []⟩, ⟨400, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5547)), 0, 0, ((Nat.shiftLeft 1 5547)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29737)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5547))], [⟨(some 0), 583, 0, false, 583⟩, ⟨(some 1), 16240, 3, false, 11828⟩], 0x4000000000000100000000000000002000000010000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_7_checked : mhnbReplayRows11_7.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_7_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_7 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
