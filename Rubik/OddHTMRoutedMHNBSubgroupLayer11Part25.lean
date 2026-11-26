module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_25 : List RawMixedReplayRow := [
  ⟨⟨1476, 0, []⟩, ⟨1476, #v[0, 0, ((Nat.shiftLeft 1 1706)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29269)), 0, ((Nat.shiftLeft 1 7098)), ((Nat.shiftLeft 1 30126)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9969)), ((Nat.shiftLeft 1 31320)), 0], [⟨(some 0), 1545, 13, true, 1487⟩, ⟨(some 1), 16716, 9, true, 1487⟩, ⟨(some 8), 2919, 7, true, 1487⟩], 0x8020000000000000000000000200004001000000000000000000000800000⟩, 0⟩,
  ⟨⟨1485, 0, []⟩, ⟨1485, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3315)), 0, 0, 0, 0], [⟨(some 0), 1537, 10, false, 37⟩], 0x40000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1497, 0, []⟩, ⟨1497, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23845)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1265, 0, false, 1265⟩], 0x400000000000000⟩, 0⟩,
  ⟨⟨1507, 0, []⟩, ⟨1507, #v[0, 0, 0, ((Nat.shiftLeft 1 30960)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40256)), 0, 0, 0], [⟨(some 2), 1256, 6, false, 902⟩], 0x80000000000000000000000000000000000000000000001000000000⟩, 0⟩,
  ⟨⟨1509, 0, []⟩, ⟨1509, #v[((Nat.shiftLeft 1 22343)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22343)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22343)), 0, 0, 0, 0], [⟨(some 3), 4267, 10, false, 1436⟩], 0x200000000000000000000000000000100000000000000000000010⟩, 0⟩,
  ⟨⟨1520, 0, []⟩, ⟨1520, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9906)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16760, 9, false, 1857⟩], 0x4000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1529, 0, []⟩, ⟨1529, #v[0, 0, ((Nat.shiftLeft 1 108) ||| (Nat.shiftLeft 1 13639)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1494, 7, false, 91⟩], 0x800000⟩, 0⟩,
  ⟨⟨1814, 0, []⟩, ⟨1814, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 360)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3819)), 0, 0, 0, 0, 0, 0], [⟨(some 8), 3111, 10, false, 2001⟩], 0x10000000000000000000000000000008000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_25_checked : mhnbReplayRows11_25.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_25_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_25 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_25_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
