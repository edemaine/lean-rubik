module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_72 : List RawMixedReplayRow := [
  ⟨⟨14132, 0, []⟩, ⟨14132, #v[0, ((Nat.shiftLeft 1 26425) ||| (Nat.shiftLeft 1 28593)), 0, 0, ((Nat.shiftLeft 1 21508)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4361)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4361)), 0, ((Nat.shiftLeft 1 32373)), 0, 0, 0, ((Nat.shiftLeft 1 29202) ||| (Nat.shiftLeft 1 29922)), 0, 0], [⟨(some 1), 9068, 11, true, 7916⟩, ⟨(some 3), 37089, 1, false, 13727⟩, ⟨(some 6), 13727, 0, false, 13727⟩, ⟨(some 8), 13909, 3, true, 1239⟩], 0x480000000010000000800000000000000400000000000008000000048000⟩, 0⟩,
  ⟨⟨15884, 0, []⟩, ⟨15884, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20996) ||| (Nat.shiftLeft 1 33756)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 36878, 4, false, 13978⟩], 0x400000000000000000000⟩, 0⟩,
  ⟨⟨16148, 0, []⟩, ⟨16148, #v[0, ((Nat.shiftLeft 1 7958)), 0, 0, ((Nat.shiftLeft 1 7958)), 0, ((Nat.shiftLeft 1 7958)), 0, 0, ((Nat.shiftLeft 1 7958)), 0, 0, ((Nat.shiftLeft 1 7958)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7958)), 0, 0, 0, ((Nat.shiftLeft 1 7958)), 0, ((Nat.shiftLeft 1 7958))], [⟨(some 8), 26162, 6, false, 308⟩], 0x400001000000000010000000000000200000001000000008000020000000100000⟩, 0⟩,
  ⟨⟨16149, 0, []⟩, ⟨16149, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23332)), 0, ((Nat.shiftLeft 1 23332) ||| (Nat.shiftLeft 1 29682)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29682)), 0], [⟨(some 2), 13978, 0, false, 13978⟩, ⟨(some 4), 37022, 11, false, 13978⟩], 0x20000000000000002800008000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨16172, 0, []⟩, ⟨16172, #v[0, 0, 0, ((Nat.shiftLeft 1 20387)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28397)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 16488, 8, false, 2228⟩, ⟨(some 1), 332, 0, false, 332⟩], 0x8000000000000000000800000000⟩, 0⟩,
  ⟨⟨16292, 0, []⟩, ⟨16292, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22543)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22543)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 14154, 6, true, 9028⟩, ⟨(some 7), 16175, 2, true, 9657⟩], 0x800000000000000000000002000000000000000000000⟩, 0⟩,
  ⟨⟨17612, 0, []⟩, ⟨17612, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23762)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23762)), 0, 0, 0, 0, 0], [⟨(some 9), 15860, 0, false, 15860⟩], 0x10000000000000000000800000000000000000000000000000000⟩, 0⟩,
  ⟨⟨17733, 0, []⟩, ⟨17733, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4079)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4079))], [⟨(some 2), 12715, 5, true, 8560⟩], 0x10000000000000000000000000000008000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_72_checked : mhnbReplayRows11_72.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_72_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_72 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_72_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
