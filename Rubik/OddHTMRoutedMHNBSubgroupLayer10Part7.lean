module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_7 : List RawMixedReplayRow := [
  ⟨⟨1884, 0, []⟩, ⟨1884, #v[0, ((Nat.shiftLeft 1 4804)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4804)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3976, 10, true, 2068⟩, ⟨(some 6), 27072, 4, true, 2068⟩], 0x2000000000000008000⟩, 0⟩,
  ⟨⟨1885, 0, []⟩, ⟨1885, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3011)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5171)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1976, 6, false, 1142⟩], 0x800000000000000000000000100000000000000⟩, 0⟩,
  ⟨⟨1886, 0, []⟩, ⟨1886, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 18157)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18157)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16998, 9, true, 2587⟩], 0x20000000000000400000000000⟩, 0⟩,
  ⟨⟨1891, 0, []⟩, ⟨1891, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29225)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17013, 11, false, 6405⟩], 0x1000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1894, 0, []⟩, ⟨1894, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15285)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4743, 10, false, 1847⟩], 0x100000000000000000000000000⟩, 0⟩,
  ⟨⟨1978, 0, []⟩, ⟨1978, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21204)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 3378, 0, false, 3378⟩], 0x10000000000000000⟩, 0⟩,
  ⟨⟨1987, 0, []⟩, ⟨1987, #v[0, ((Nat.shiftLeft 1 1993)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23854)), 0, 0, ((Nat.shiftLeft 1 17017)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8909))], [⟨(some 0), 1875, 10, false, 471⟩, ⟨(some 9), 32226, 2, true, 5821⟩], 0x4000000000000000000000000000000001000000008000000000000000200000⟩, 0⟩,
  ⟨⟨2025, 0, []⟩, ⟨2025, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4275)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4401, 13, false, 2217⟩], 0x100000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_7_checked : mhnbReplayRows10_7.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_7_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_7 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
