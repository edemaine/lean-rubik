module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_66 : List RawMixedReplayRow := [
  ⟨⟨8565, 0, []⟩, ⟨8565, #v[0, ((Nat.shiftLeft 1 751)), ((Nat.shiftLeft 1 751)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22240)), 0, 0, ((Nat.shiftLeft 1 8427) ||| (Nat.shiftLeft 1 23140)), 0, 0], [⟨(some 0), 8977, 12, true, 3092⟩, ⟨(some 1), 13593, 15, true, 7913⟩, ⟨(some 9), 8617, 4, true, 2743⟩], 0x10000010000000000000000000000000000000000000000000001002000⟩, 0⟩,
  ⟨⟨8598, 0, []⟩, ⟨8598, #v[0, 0, 0, ((Nat.shiftLeft 1 37871)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31886)), 0, 0, 0, ((Nat.shiftLeft 1 2985) ||| (Nat.shiftLeft 1 24786)), ((Nat.shiftLeft 1 37871)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37871) ||| (Nat.shiftLeft 1 39240)), 0, ((Nat.shiftLeft 1 2985) ||| (Nat.shiftLeft 1 11082)), ((Nat.shiftLeft 1 31886))], [⟨(some 8), 36935, 8, true, 6405⟩, ⟨(some 9), 8585, 11, true, 6405⟩], 0x401000006000000000000000080200000000001000000000000000040000000000⟩, 0⟩,
  ⟨⟨8815, 0, []⟩, ⟨8815, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29491)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 13743, 6, false, 6280⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8819, 0, []⟩, ⟨8819, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38834)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35477)), 0], [⟨(some 6), 23908, 10, false, 6268⟩, ⟨(some 7), 28949, 13, false, 9286⟩], 0x400000000000000000000000000000000000000000000004000000000000000⟩, 0⟩,
  ⟨⟨8908, 0, []⟩, ⟨8908, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3315)), 0, 0, 0], [⟨(some 3), 6831, 15, false, 6645⟩], 0x100000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8909, 0, []⟩, ⟨8909, #v[0, ((Nat.shiftLeft 1 3778) ||| (Nat.shiftLeft 1 31143)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29761)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19238)), 0], [⟨(some 4), 6020, 1, true, 884⟩, ⟨(some 5), 4018, 0, true, 3766⟩, ⟨(some 8), 39152, 13, true, 7675⟩, ⟨(some 9), 5069, 7, true, 3388⟩], 0x800000000000000000000000200000000000000000000000000000000030000⟩, 0⟩,
  ⟨⟨8929, 0, []⟩, ⟨8929, #v[0, ((Nat.shiftLeft 1 6925)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6925)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 6058, 14, false, 1197⟩], 0x1000000000000000000000000000000000000000000010000⟩, 0⟩,
  ⟨⟨8935, 0, []⟩, ⟨8935, #v[0, 0, 0, ((Nat.shiftLeft 1 24015)), 0, 0, 0, ((Nat.shiftLeft 1 23503)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23503)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23503) ||| (Nat.shiftLeft 1 24015)), 0], [⟨(some 2), 9650, 11, true, 9306⟩, ⟨(some 7), 29185, 9, true, 9268⟩], 0x420000000000000000000000004000000000000000100000000020000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_66_checked : mhnbReplayRows11_66.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_66_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_66 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_66_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
