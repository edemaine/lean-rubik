module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_2 : List RawMixedReplayRow := [
  ⟨⟨78, 0, []⟩, ⟨78, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35842)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15918, 9, true, 2300⟩], 0x4000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨90, 0, []⟩, ⟨90, #v[0, ((Nat.shiftLeft 1 19300)), ((Nat.shiftLeft 1 19300)), 0, 0, ((Nat.shiftLeft 1 19899)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26193)), 0, 0, ((Nat.shiftLeft 1 19300) ||| (Nat.shiftLeft 1 26193)), ((Nat.shiftLeft 1 18246)), 0, ((Nat.shiftLeft 1 20455) ||| (Nat.shiftLeft 1 26193)), 0, ((Nat.shiftLeft 1 19300))], [⟨(some 0), 50, 0, false, 50⟩, ⟨(some 2), 594, 12, true, 145⟩, ⟨(some 3), 618, 2, false, 50⟩, ⟨(some 9), 30570, 2, false, 332⟩], 0x100000c0000040200000001000000000000000000000000020000000002004000⟩, 0⟩,
  ⟨⟨102, 0, []⟩, ⟨102, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21575)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15942, 5, true, 3020⟩], 0x800000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨122, 0, []⟩, ⟨122, #v[0, ((Nat.shiftLeft 1 33898)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33898)), 0, 0, ((Nat.shiftLeft 1 38841)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 138, 11, false, 122⟩], 0x2000000010000000000000000000001000⟩, 0⟩,
  ⟨⟨126, 0, []⟩, ⟨126, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 653)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 653)), 0, 0, ((Nat.shiftLeft 1 36783)), ((Nat.shiftLeft 1 653)), 0, 0, 0], [⟨(some 3), 583, 0, false, 583⟩, ⟨(some 6), 27486, 5, false, 583⟩], 0x100200000008000000000000000000000001000000000000000000000⟩, 0⟩,
  ⟨⟨131, 0, []⟩, ⟨131, #v[0, 0, ((Nat.shiftLeft 1 11910)), ((Nat.shiftLeft 1 16296)), 0, ((Nat.shiftLeft 1 16296)), 0, 0, ((Nat.shiftLeft 1 35230)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4019) ||| (Nat.shiftLeft 1 16296) ||| (Nat.shiftLeft 1 35230)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 135, 11, false, 131⟩, ⟨(some 4), 608, 11, true, 82⟩, ⟨(some 5), 22445, 13, true, 5242⟩], 0x11000000000000020000002000008000800000⟩, 0⟩,
  ⟨⟨136, 0, []⟩, ⟨136, #v[((Nat.shiftLeft 1 23662)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6425)), 0, 0, ((Nat.shiftLeft 1 33912) ||| (Nat.shiftLeft 1 38765)), 0, 0, 0, 0], [⟨(some 0), 127, 0, false, 127⟩, ⟨(some 4), 621, 11, true, 65⟩, ⟨(some 7), 8057, 1, true, 5225⟩], 0x2040000010000000000000000000000000000000000000000000020⟩, 0⟩,
  ⟨⟨137, 0, []⟩, ⟨137, #v[0, 0, 0, ((Nat.shiftLeft 1 16243) ||| (Nat.shiftLeft 1 35350)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35350)), 0, 0, ((Nat.shiftLeft 1 35350)), ((Nat.shiftLeft 1 35350)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35350)), 0, 0, 0, 0], [⟨(some 0), 126, 0, false, 126⟩, ⟨(some 1), 15977, 1, false, 11661⟩], 0x40000000000000801000000008000000000000000000c00000000⟩, 0⟩
]

private theorem mhnbReplayRows11_2_checked : mhnbReplayRows11_2.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_2_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_2 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
