module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_61 : List RawMixedReplayRow := [
  ⟨⟨1947, 0, []⟩, ⟨1947, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6490) ||| (Nat.shiftLeft 1 9468)), 0, 0, 0, ((Nat.shiftLeft 1 5650)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4366, 7, true, 45⟩, ⟨(some 5), 22131, 4, true, 5205⟩, ⟨(some 7), 6969, 11, true, 5793⟩], 0x4000000000280000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1948, 0, []⟩, ⟨1948, #v[((Nat.shiftLeft 1 2476)), 0, ((Nat.shiftLeft 1 26450) ||| (Nat.shiftLeft 1 34116)), ((Nat.shiftLeft 1 2232) ||| (Nat.shiftLeft 1 23032)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18942)), ((Nat.shiftLeft 1 2232) ||| (Nat.shiftLeft 1 2476) ||| (Nat.shiftLeft 1 13103)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26450) ||| (Nat.shiftLeft 1 32409)), ((Nat.shiftLeft 1 17007)), ((Nat.shiftLeft 1 2476)), ((Nat.shiftLeft 1 17827)), 0, 0, ((Nat.shiftLeft 1 19925))], [⟨(some 0), 1919, 0, false, 1919⟩, ⟨(some 1), 17080, 11, false, 6232⟩, ⟨(some 2), 1366, 0, false, 1366⟩, ⟨(some 7), 6970, 7, true, 5344⟩, ⟨(some 8), 3402, 0, false, 3402⟩], 0x4000002000100090200000000000000000418010000000000000040401000008⟩, 0⟩,
  ⟨⟨1950, 0, []⟩, ⟨1950, #v[0, 0, ((Nat.shiftLeft 1 16869)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5606)), ((Nat.shiftLeft 1 8055)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5606)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16869) ||| (Nat.shiftLeft 1 23559)), 0, 0], [⟨(some 0), 1913, 10, false, 1863⟩, ⟨(some 1), 17072, 9, true, 3047⟩, ⟨(some 8), 3388, 0, false, 3388⟩], 0x20000000000000000400000000000800010000000000000000001000000⟩, 0⟩,
  ⟨⟨1953, 0, []⟩, ⟨1953, #v[0, 0, ((Nat.shiftLeft 1 20822)), 0, ((Nat.shiftLeft 1 30000)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19071)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1908, 10, false, 1813⟩, ⟨(some 1), 17071, 11, false, 6223⟩, ⟨(some 3), 3755, 10, false, 3449⟩], 0x200000000000000000000000000000000001000000800000⟩, 0⟩,
  ⟨⟨1954, 0, []⟩, ⟨1954, #v[0, ((Nat.shiftLeft 1 3905)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32243, 1, false, 6659⟩], 0x200000⟩, 0⟩,
  ⟨⟨1955, 0, []⟩, ⟨1955, #v[0, ((Nat.shiftLeft 1 11202)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11202)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8369)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11202)), ((Nat.shiftLeft 1 11202)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8369))], [⟨(some 8), 3385, 0, false, 3385⟩], 0x400000000000008010000000000000000400000000000008000000000000100000⟩, 0⟩,
  ⟨⟨1964, 0, []⟩, ⟨1964, #v[0, ((Nat.shiftLeft 1 5836) ||| (Nat.shiftLeft 1 20849)), ((Nat.shiftLeft 1 5836)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22447)), 0, 0, ((Nat.shiftLeft 1 22447)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13341)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 1346, 0, false, 1346⟩, ⟨(some 7), 6981, 11, true, 5801⟩], 0x8000000000000000000400000000100000000000040004000⟩, 0⟩,
  ⟨⟨1965, 0, []⟩, ⟨1965, #v[0, ((Nat.shiftLeft 1 2512)), ((Nat.shiftLeft 1 16434)), 0, ((Nat.shiftLeft 1 37001)), ((Nat.shiftLeft 1 28935)), 0, 0, ((Nat.shiftLeft 1 28935)), ((Nat.shiftLeft 1 23209) ||| (Nat.shiftLeft 1 26005) ||| (Nat.shiftLeft 1 32205)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35024)), 0], [⟨(some 1), 17086, 7, false, 5339⟩, ⟨(some 8), 3393, 10, false, 2387⟩, ⟨(some 9), 32254, 3, false, 5799⟩], 0x10000000000000000000000000000000002022000000010000400080100000⟩, 0⟩
]

private theorem mhnbReplayRows12_61_checked : mhnbReplayRows12_61.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_61_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_61 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_61_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
