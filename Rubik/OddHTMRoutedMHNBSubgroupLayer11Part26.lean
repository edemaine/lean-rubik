module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_26 : List RawMixedReplayRow := [
  ⟨⟨1817, 0, []⟩, ⟨1817, #v[0, 0, 0, ((Nat.shiftLeft 1 4781)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16985, 11, false, 5921⟩], 0x800000000⟩, 0⟩,
  ⟨⟨1828, 0, []⟩, ⟨1828, #v[0, 0, 0, ((Nat.shiftLeft 1 4260)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4260)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20623)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 2039, 0, false, 2039⟩, ⟨(some 8), 3042, 5, true, 1182⟩], 0x10000000000000000000800000000000000000000400000000⟩, 0⟩,
  ⟨⟨1829, 0, []⟩, ⟨1829, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32630)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 16955, 11, false, 6159⟩], 0x200000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1836, 0, []⟩, ⟨1836, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24990)), ((Nat.shiftLeft 1 37028)), 0, 0, ((Nat.shiftLeft 1 23642)), 0, ((Nat.shiftLeft 1 19415)), 0, ((Nat.shiftLeft 1 23549)), ((Nat.shiftLeft 1 19415)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2025, 0, false, 2025⟩, ⟨(some 1), 16958, 9, true, 1847⟩], 0x400800002000010000000080080000000000000000⟩, 0⟩,
  ⟨⟨1837, 0, []⟩, ⟨1837, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14917)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14917) ||| (Nat.shiftLeft 1 39236)), 0, ((Nat.shiftLeft 1 14917))], [⟨(some 0), 2024, 10, true, 1867⟩, ⟨(some 8), 3038, 10, false, 1952⟩], 0x4001010000000000000000400000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1847, 0, []⟩, ⟨1847, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 24914)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2020, 4, false, 131⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨1859, 0, []⟩, ⟨1859, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35307)), 0], [⟨(some 6), 27053, 8, false, 1859⟩], 0x200000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1867, 0, []⟩, ⟨1867, #v[0, 0, ((Nat.shiftLeft 1 2805)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2805)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1164, 0, false, 1164⟩], 0x40000000000000000002000000⟩, 0⟩
]

private theorem mhnbReplayRows11_26_checked : mhnbReplayRows11_26.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_26_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_26 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_26_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
