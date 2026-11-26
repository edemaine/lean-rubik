module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_67 : List RawMixedReplayRow := [
  ⟨⟨8946, 0, []⟩, ⟨8946, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25624)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30513)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1797))], [⟨(some 3), 6770, 6, false, 1004⟩, ⟨(some 4), 6064, 6, false, 5829⟩, ⟨(some 8), 39133, 15, false, 2541⟩], 0x40000000000000000000040000000000000000000100000000000000000000000⟩, 0⟩,
  ⟨⟨8999, 0, []⟩, ⟨8999, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35130)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39198, 8, false, 9268⟩], 0x2000000000000000000000000⟩, 0⟩,
  ⟨⟨9028, 0, []⟩, ⟨9028, #v[0, 0, 0, ((Nat.shiftLeft 1 6169)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 39033, 1, true, 7737⟩], 0x40000000000⟩, 0⟩,
  ⟨⟨9029, 0, []⟩, ⟨9029, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21857) ||| (Nat.shiftLeft 1 32395)), 0, 0, ((Nat.shiftLeft 1 21857)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21857)), 0], [⟨(some 7), 29099, 14, false, 6213⟩, ⟨(some 9), 5459, 11, false, 5199⟩], 0x1000000000000000040000000280000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9043, 0, []⟩, ⟨9043, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1053)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 14084, 12, false, 8789⟩], 0x80000000000000000000⟩, 0⟩,
  ⟨⟨9055, 0, []⟩, ⟨9055, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19530)), 0, 0, ((Nat.shiftLeft 1 19530) ||| (Nat.shiftLeft 1 20555)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19530)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19530) ||| (Nat.shiftLeft 1 20555)), 0], [⟨(some 4), 6142, 1, true, 883⟩, ⟨(some 5), 4165, 0, true, 883⟩], 0x80000000000000000000000010000000000000400000002000000000000000⟩, 0⟩,
  ⟨⟨9114, 0, []⟩, ⟨9114, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26519)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29692)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 14145, 4, false, 7115⟩, ⟨(some 3), 6905, 13, true, 6761⟩], 0x400000000000000000000100000000000000000000000⟩, 0⟩,
  ⟨⟨9275, 0, []⟩, ⟨9275, #v[((Nat.shiftLeft 1 18209) ||| (Nat.shiftLeft 1 25640)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34492)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18209)), 0], [⟨(some 0), 8271, 6, true, 7433⟩, ⟨(some 2), 9512, 8, false, 6271⟩, ⟨(some 4), 6271, 0, false, 6271⟩], 0x8000000000000000800000000000000000000000000000000000000000022⟩, 0⟩
]

private theorem mhnbReplayRows11_67_checked : mhnbReplayRows11_67.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_67_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_67 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_67_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
