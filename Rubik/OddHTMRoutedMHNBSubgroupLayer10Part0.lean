module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_0 : List RawMixedReplayRow := [
  ⟨⟨33, 0, []⟩, ⟨33, #v[((Nat.shiftLeft 1 10662)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 108, 0, false, 108⟩], 0x2⟩, 0⟩,
  ⟨⟨126, 0, []⟩, ⟨126, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 30303)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30303)), 0, 0, ((Nat.shiftLeft 1 30303)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30303)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30303))], [⟨(some 3), 583, 0, false, 583⟩, ⟨(some 6), 27486, 5, false, 583⟩], 0x100000000000000400000000000000010000000080000000000008000000000000⟩, 0⟩,
  ⟨⟨127, 0, []⟩, ⟨127, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33602)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8041, 8, false, 2287⟩], 0x100000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨131, 0, []⟩, ⟨131, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27941)), 0, ((Nat.shiftLeft 1 35007)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 80, 0, true, 62⟩, ⟨(some 8), 4739, 10, true, 2025⟩], 0x1000100000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨157, 0, []⟩, ⟨157, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30891)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 22503, 2, true, 6351⟩], 0x200000000000000000000000000⟩, 0⟩,
  ⟨⟨161, 0, []⟩, ⟨161, #v[0, 0, ((Nat.shiftLeft 1 2933)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36755)), 0, 0], [⟨(some 4), 644, 0, true, 356⟩, ⟨(some 6), 27521, 13, false, 7173⟩], 0x400000000000000000000000000000000000000000000000000008000000⟩, 0⟩,
  ⟨⟨165, 0, []⟩, ⟨165, #v[0, ((Nat.shiftLeft 1 7131) ||| (Nat.shiftLeft 1 30325)), 0, 0, ((Nat.shiftLeft 1 21241)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12271)), 0, 0, ((Nat.shiftLeft 1 21241))], [⟨(some 0), 217, 0, false, 217⟩, ⟨(some 5), 22508, 11, false, 8204⟩, ⟨(some 9), 30381, 2, true, 1978⟩], 0x800000000020000000000000000000000000000000000000000040000000021000⟩, 0⟩,
  ⟨⟨217, 0, []⟩, ⟨217, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35394)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 0, 0, false, 0⟩], 0x100000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_0_checked : mhnbReplayRows10_0.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_0_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_0 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
