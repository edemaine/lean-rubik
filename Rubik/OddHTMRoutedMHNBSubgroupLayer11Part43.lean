module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_43 : List RawMixedReplayRow := [
  ⟨⟨5349, 0, []⟩, ⟨5349, #v[0, 0, 0, ((Nat.shiftLeft 1 19344)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15565)), 0, 0, 0, ((Nat.shiftLeft 1 19344)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5713, 3, false, 583⟩, ⟨(some 9), 8709, 7, false, 1991⟩], 0x200000000000010000000000000080000000000⟩, 0⟩,
  ⟨⟨5359, 0, []⟩, ⟨5359, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13464)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 25633, 11, true, 1945⟩], 0x800000000000000000000000000⟩, 0⟩,
  ⟨⟨5361, 0, []⟩, ⟨5361, #v[((Nat.shiftLeft 1 8654)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8654)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8654)), 0, 0, 0], [⟨(some 2), 5383, 0, false, 5383⟩, ⟨(some 7), 25635, 2, false, 1411⟩], 0x1000000000000000002000000000000000000000000000000000000008⟩, 0⟩,
  ⟨⟨5362, 0, []⟩, ⟨5362, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37422)), 0], [⟨(some 2), 5387, 0, false, 5387⟩], 0x20000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5363, 0, []⟩, ⟨5363, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28975)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39928, 14, false, 6157⟩], 0x80000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5368, 0, []⟩, ⟨5368, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27605)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5695, 11, false, 5359⟩], 0x1000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5372, 0, []⟩, ⟨5372, #v[0, 0, 0, ((Nat.shiftLeft 1 10344) ||| (Nat.shiftLeft 1 19149) ||| (Nat.shiftLeft 1 21612)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12003)), 0, 0, 0], [⟨(some 0), 5688, 5, false, 2209⟩, ⟨(some 1), 11855, 0, false, 11855⟩, ⟨(some 8), 39930, 12, true, 2614⟩], 0x2000000000000000000000000000000000000000000000000c00000000⟩, 0⟩,
  ⟨⟨5383, 0, []⟩, ⟨5383, #v[0, 0, ((Nat.shiftLeft 1 29261)), 0, ((Nat.shiftLeft 1 4794)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1431)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11867, 12, false, 7049⟩, ⟨(some 6), 23497, 10, false, 5359⟩, ⟨(some 8), 39959, 9, false, 6159⟩], 0x400000000000000400080000000⟩, 0⟩
]

private theorem mhnbReplayRows11_43_checked : mhnbReplayRows11_43.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_43_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_43 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_43_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
