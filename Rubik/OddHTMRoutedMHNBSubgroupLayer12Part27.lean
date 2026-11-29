module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_27 : List RawMixedReplayRow := [
  ⟨⟨946, 0, []⟩, ⟨946, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22310)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22310))], [⟨(some 9), 32622, 1, true, 7729⟩], 0x800000000000000000000000000000000000000000000000000040000000000000⟩, 0⟩,
  ⟨⟨947, 0, []⟩, ⟨947, #v[0, (decodePositions 4 0xdf2a19fac325c003c2), ((Nat.shiftLeft 1 25804)), 0, 0, 0, ((Nat.shiftLeft 1 11267) ||| (Nat.shiftLeft 1 29940)), 0, 0, ((Nat.shiftLeft 1 1823) ||| (Nat.shiftLeft 1 30180)), ((Nat.shiftLeft 1 26326)), 0, ((Nat.shiftLeft 1 1823)), 0, ((Nat.shiftLeft 1 26326)), ((Nat.shiftLeft 1 25784)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16124)), ((Nat.shiftLeft 1 25405)), 0, 0], [⟨(some 0), 879, 0, false, 879⟩, ⟨(some 1), 15347, 11, false, 1287⟩, ⟨(some 8), 1139, 0, false, 1139⟩], 0x20040000000000000400800004000008020000008100000000080101000⟩, 0⟩,
  ⟨⟨949, 0, []⟩, ⟨949, #v[0, 0, ((Nat.shiftLeft 1 25634)), 0, ((Nat.shiftLeft 1 1031) ||| (Nat.shiftLeft 1 4156)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25634)), ((Nat.shiftLeft 1 25634)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25634)), 0, ((Nat.shiftLeft 1 25634))], [⟨(some 2), 3618, 13, false, 26⟩, ⟨(some 7), 5990, 8, true, 5879⟩], 0x200000800000000000000000000000008010000000000000000000800002000000⟩, 0⟩,
  ⟨⟨950, 0, []⟩, ⟨950, #v[0, ((Nat.shiftLeft 1 14108)), 0, 0, ((Nat.shiftLeft 1 20422)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14108)), ((Nat.shiftLeft 1 23101) ||| (Nat.shiftLeft 1 30156)), ((Nat.shiftLeft 1 19989)), ((Nat.shiftLeft 1 14108)), ((Nat.shiftLeft 1 23101) ||| (Nat.shiftLeft 1 25608)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37931)), ((Nat.shiftLeft 1 7370) ||| (Nat.shiftLeft 1 23101) ||| (Nat.shiftLeft 1 33944)), 0], [⟨(some 0), 874, 0, false, 874⟩, ⟨(some 1), 15350, 11, false, 1282⟩, ⟨(some 4), 2135, 10, false, 1385⟩, ⟨(some 8), 1142, 0, false, 1142⟩], 0x810010000000000020000880100004000000000000000000002000000002000⟩, 0⟩,
  ⟨⟨951, 0, []⟩, ⟨951, #v[0, 0, ((Nat.shiftLeft 1 29575)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36600)), 0, 0, ((Nat.shiftLeft 1 38645)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 875, 0, false, 875⟩, ⟨(some 1), 15351, 11, false, 1283⟩, ⟨(some 6), 26152, 1, true, 6280⟩], 0x400000004000000000000000000000000020000000⟩, 0⟩,
  ⟨⟨953, 0, []⟩, ⟨953, #v[((Nat.shiftLeft 1 38973)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2933)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2933) ||| (Nat.shiftLeft 1 38973)), 0], [⟨(some 8), 1145, 0, false, 1145⟩, ⟨(some 9), 32630, 4, false, 6103⟩], 0x1800000000000000040000000000000000000000000000000000000000000200⟩, 0⟩,
  ⟨⟨954, 0, []⟩, ⟨954, #v[((Nat.shiftLeft 1 34277) ||| (Nat.shiftLeft 1 37381)), 0, 0, ((Nat.shiftLeft 1 13543)), 0, 0, ((Nat.shiftLeft 1 10322)), 0, ((Nat.shiftLeft 1 13543)), 0, 0, 0, ((Nat.shiftLeft 1 18659)), 0, ((Nat.shiftLeft 1 30399) ||| (Nat.shiftLeft 1 37381)), ((Nat.shiftLeft 1 20045)), 0, ((Nat.shiftLeft 1 5582)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30399)), ((Nat.shiftLeft 1 17025))], [⟨(some 0), 866, 9, true, 752⟩, ⟨(some 2), 3613, 13, false, 32⟩, ⟨(some 4), 2125, 3, true, 1411⟩, ⟨(some 5), 21100, 5, false, 2026⟩, ⟨(some 7), 5982, 5, true, 3023⟩, ⟨(some 8), 1146, 5, true, 766⟩], 0x80400000000000001000000442000040000000001000008000000020000000008⟩, 0⟩,
  ⟨⟨955, 0, []⟩, ⟨955, #v[((Nat.shiftLeft 1 6382) ||| (Nat.shiftLeft 1 9968)), 0, ((Nat.shiftLeft 1 8794) ||| (Nat.shiftLeft 1 35449) ||| (Nat.shiftLeft 1 36777)), ((Nat.shiftLeft 1 6550)), ((Nat.shiftLeft 1 35449)), 0, ((Nat.shiftLeft 1 30671) ||| (Nat.shiftLeft 1 33411)), ((Nat.shiftLeft 1 20657) ||| (Nat.shiftLeft 1 32305)), ((Nat.shiftLeft 1 6382) ||| (Nat.shiftLeft 1 18848) ||| (Nat.shiftLeft 1 23640)), ((Nat.shiftLeft 1 18803) ||| (Nat.shiftLeft 1 21002) ||| (Nat.shiftLeft 1 33411)), ((Nat.shiftLeft 1 6550)), 0, ((Nat.shiftLeft 1 35449)), 0, (decodePositions 4 0x108e01b5a82858818ee), ((Nat.shiftLeft 1 7532) ||| (Nat.shiftLeft 1 7779)), 0, ((Nat.shiftLeft 1 33411)), 0, 0, ((Nat.shiftLeft 1 1490)), 0, 0, 0], [⟨(some 0), 867, 0, false, 867⟩, ⟨(some 1), 15355, 12, true, 185⟩, ⟨(some 3), 4891, 12, false, 955⟩, ⟨(some 4), 2124, 0, false, 2124⟩, ⟨(some 5), 21101, 4, false, 5387⟩, ⟨(some 6), 26137, 8, true, 2381⟩, ⟨(some 8), 1147, 0, false, 1147⟩, ⟨(some 9), 32617, 12, true, 2381⟩], 0x40000000800080401800020000100604048042800002004089000006⟩, 0⟩
]

private theorem mhnbReplayRows12_27_checked : mhnbReplayRows12_27.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_27_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_27 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_27_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
