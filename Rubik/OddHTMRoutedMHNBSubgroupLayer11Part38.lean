module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_38 : List RawMixedReplayRow := [
  ⟨⟨3045, 0, []⟩, ⟨3045, #v[0, ((Nat.shiftLeft 1 3528)), 0, 0, ((Nat.shiftLeft 1 3528)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 3520, 10, false, 2122⟩, ⟨(some 5), 20348, 2, true, 1255⟩], 0x4000000010000⟩, 0⟩,
  ⟨⟨3092, 0, []⟩, ⟨3092, #v[0, ((Nat.shiftLeft 1 4058)), (decodePositions 4 0x13478116ec098d00fda), 0, ((Nat.shiftLeft 1 4058)), 0, 0, ((Nat.shiftLeft 1 25992) ||| (Nat.shiftLeft 1 38216)), ((Nat.shiftLeft 1 25992)), 0, ((Nat.shiftLeft 1 3517)), 0, 0, ((Nat.shiftLeft 1 38216)), ((Nat.shiftLeft 1 9145) ||| (Nat.shiftLeft 1 14723)), ((Nat.shiftLeft 1 4058)), 0, 0, 0, ((Nat.shiftLeft 1 7513) ||| (Nat.shiftLeft 1 14723)), ((Nat.shiftLeft 1 7224)), 0, ((Nat.shiftLeft 1 16161)), ((Nat.shiftLeft 1 7037) ||| (Nat.shiftLeft 1 9349))], [⟨(some 0), 3768, 10, true, 386⟩, ⟨(some 2), 2996, 0, false, 2996⟩, ⟨(some 3), 3377, 10, false, 874⟩, ⟨(some 4), 3593, 10, false, 2073⟩, ⟨(some 5), 20373, 2, true, 1991⟩, ⟨(some 7), 7412, 0, false, 7412⟩, ⟨(some 8), 1885, 0, false, 1885⟩], 0x14008001002800000000020048008000000800001002200000000800082080000⟩, 0⟩,
  ⟨⟨3094, 0, []⟩, ⟨3094, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37326)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 3773, 10, true, 165⟩], 0x100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3378, 0, []⟩, ⟨3378, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25533)), 0, 0, 0, 0, 0], [⟨(some 9), 33619, 1, false, 1978⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3380, 0, []⟩, ⟨3380, #v[0, 0, 0, ((Nat.shiftLeft 1 35454)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35454)), 0, 0, ((Nat.shiftLeft 1 3318) ||| (Nat.shiftLeft 1 18223)), ((Nat.shiftLeft 1 3318)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3960, 4, false, 384⟩, ⟨(some 3), 3089, 10, false, 1235⟩, ⟨(some 6), 28581, 15, false, 1235⟩], 0x4009000000040000000000000000010000000000⟩, 0⟩,
  ⟨⟨3387, 0, []⟩, ⟨3387, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 28616)), 0, 0, 0, ((Nat.shiftLeft 1 156)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 156)), ((Nat.shiftLeft 1 28616))], [⟨(some 0), 4075, 10, true, 1843⟩, ⟨(some 8), 1952, 0, false, 1952⟩], 0x400008000000000000000000000000000000000000020000000020000000000000⟩, 0⟩,
  ⟨⟨3402, 0, []⟩, ⟨3402, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25001))], [⟨(some 0), 4058, 4, false, 151⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3405, 0, []⟩, ⟨3405, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8094)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1946, 9, false, 1164⟩], 0x8000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_38_checked : mhnbReplayRows11_38.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_38_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_38 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_38_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
