module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_48 : List RawMixedReplayRow := [
  ⟨⟨1349, 0, []⟩, ⟨1349, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30454)), ((Nat.shiftLeft 1 31158)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24418)), ((Nat.shiftLeft 1 25366)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1078, 10, true, 971⟩, ⟨(some 1), 15749, 11, false, 1165⟩, ⟨(some 9), 33119, 12, false, 7677⟩], 0x400400000000000000000048000000000000000000000⟩, 0⟩,
  ⟨⟨1350, 0, []⟩, ⟨1350, #v[((Nat.shiftLeft 1 13802)), 0, 0, 0, ((Nat.shiftLeft 1 12076)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12076)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13802)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9018)), 0, 0, ((Nat.shiftLeft 1 12788) ||| (Nat.shiftLeft 1 36576)), 0], [⟨(some 0), 1073, 10, true, 1007⟩, ⟨(some 1), 15750, 11, false, 1158⟩], 0x10000000080000000000000800000000000010000000000000200000000002⟩, 0⟩,
  ⟨⟨1351, 0, []⟩, ⟨1351, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31013)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18731)), 0], [⟨(some 2), 3750, 10, false, 3386⟩, ⟨(some 3), 4353, 10, false, 2927⟩], 0x20000000000000000000000000000000040000000000000000000000000000⟩, 0⟩,
  ⟨⟨1352, 0, []⟩, ⟨1352, #v[0, ((Nat.shiftLeft 1 12544)), 0, 0, ((Nat.shiftLeft 1 1512) ||| (Nat.shiftLeft 1 22415)), 0, ((Nat.shiftLeft 1 33249) ||| (Nat.shiftLeft 1 33562)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1512)), 0, 0, 0, 0, 0, (decodePositions 4 0xb44815e3c1923812d6), ((Nat.shiftLeft 1 33249) ||| (Nat.shiftLeft 1 33562)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7744))], [⟨(some 0), 1069, 12, true, 931⟩, ⟨(some 2), 3755, 10, false, 3449⟩, ⟨(some 4), 1953, 0, false, 1953⟩, ⟨(some 5), 21548, 10, false, 7892⟩, ⟨(some 7), 6459, 8, false, 1425⟩], 0x20000000000000020a500000000000000080000000000004000002800000004000⟩, 0⟩,
  ⟨⟨1356, 0, []⟩, ⟨1356, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 25230)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21060)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11748) ||| (Nat.shiftLeft 1 39410))], [⟨(some 3), 4344, 7, false, 26⟩, ⟨(some 6), 26629, 1, false, 12574⟩, ⟨(some 9), 33109, 12, true, 1415⟩], 0x100000000000010000000000000000000000000000000000000001000000000000⟩, 0⟩,
  ⟨⟨1357, 0, []⟩, ⟨1357, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23887)), 0, ((Nat.shiftLeft 1 23887)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 738)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1064, 10, true, 1015⟩, ⟨(some 1), 15757, 2, true, 327⟩], 0x100000000000000000010000040000000000000000000000⟩, 0⟩,
  ⟨⟨1360, 0, []⟩, ⟨1360, #v[0, ((Nat.shiftLeft 1 31556)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4324)), 0, 0, 0, 0, 0], [⟨(some 2), 3765, 0, true, 3449⟩], 0x200000000000000000000000000000000000000000000004000⟩, 0⟩,
  ⟨⟨1361, 0, []⟩, ⟨1361, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 6360)), 0, 0, ((Nat.shiftLeft 1 1161)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21989)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17712)), ((Nat.shiftLeft 1 27540)), 0, ((Nat.shiftLeft 1 23358))], [⟨(some 0), 1062, 10, true, 967⟩, ⟨(some 1), 15761, 11, false, 1169⟩, ⟨(some 2), 3764, 0, true, 3596⟩, ⟨(some 4), 1958, 10, false, 902⟩], 0x8000100040000000000000002000000000000000000100000000200000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_48_checked : mhnbReplayRows12_48.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_48_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_48 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_48_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
