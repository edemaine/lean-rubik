module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_51 : List RawMixedReplayRow := [
  ⟨⟨1389, 0, []⟩, ⟨1389, #v[((Nat.shiftLeft 1 14102)), 0, 0, ((Nat.shiftLeft 1 40168)), 0, ((Nat.shiftLeft 1 632)), ((Nat.shiftLeft 1 33594)), ((Nat.shiftLeft 1 39421)), 0, ((Nat.shiftLeft 1 21465)), 0, ((Nat.shiftLeft 1 26114)), 0, 0, 0, ((Nat.shiftLeft 1 33594)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14102)), 0, 0, 0], [⟨(some 0), 1033, 0, false, 1033⟩, ⟨(some 1), 15789, 2, true, 1049⟩, ⟨(some 8), 741, 1, false, 737⟩, ⟨(some 9), 33051, 6, false, 6442⟩], 0x4000000000000000400000000400002000000040080100000800000400⟩, 0⟩,
  ⟨⟨1391, 0, []⟩, ⟨1391, #v[((Nat.shiftLeft 1 33344)), 0, 0, ((Nat.shiftLeft 1 3602)), 0, ((Nat.shiftLeft 1 3602) ||| (Nat.shiftLeft 1 34650) ||| (Nat.shiftLeft 1 38883)), 0, ((Nat.shiftLeft 1 33344)), ((Nat.shiftLeft 1 3602)), 0, ((Nat.shiftLeft 1 14263) ||| (Nat.shiftLeft 1 33344)), 0, 0, ((Nat.shiftLeft 1 3602) ||| (Nat.shiftLeft 1 38883)), ((Nat.shiftLeft 1 33344)), 0, ((Nat.shiftLeft 1 3602) ||| (Nat.shiftLeft 1 32560) ||| (Nat.shiftLeft 1 34650)), 0, 0, 0, ((Nat.shiftLeft 1 3602)), 0, ((Nat.shiftLeft 1 3602) ||| (Nat.shiftLeft 1 36574)), 0], [⟨(some 2), 3782, 6, false, 1232⟩, ⟨(some 3), 4390, 7, false, 95⟩, ⟨(some 6), 26573, 8, true, 2375⟩, ⟨(some 7), 6395, 0, false, 6395⟩], 0x200000100000000001800002008000000440000800100000800002000000008⟩, 0⟩,
  ⟨⟨1399, 0, []⟩, ⟨1399, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37433) ||| (Nat.shiftLeft 1 39822)), 0, 0, ((Nat.shiftLeft 1 16540)), 0, 0, 0, 0, ((Nat.shiftLeft 1 39822)), 0, ((Nat.shiftLeft 1 33816)), ((Nat.shiftLeft 1 37866)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22712)), 0, 0], [⟨(some 0), 1024, 10, true, 987⟩, ⟨(some 1), 15799, 11, false, 1399⟩, ⟨(some 8), 807, 0, true, 755⟩], 0x10000000000020040000100000000000002000000010200000000000000⟩, 0⟩,
  ⟨⟨1401, 0, []⟩, ⟨1401, #v[((Nat.shiftLeft 1 30652) ||| (Nat.shiftLeft 1 31797)), ((Nat.shiftLeft 1 1765) ||| (Nat.shiftLeft 1 11027) ||| (Nat.shiftLeft 1 12532)), 0, ((Nat.shiftLeft 1 1528) ||| (Nat.shiftLeft 1 3035)), ((Nat.shiftLeft 1 26459)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1438) ||| (Nat.shiftLeft 1 8790)), ((Nat.shiftLeft 1 2397)), 0, ((Nat.shiftLeft 1 12490)), ((Nat.shiftLeft 1 2397) ||| (Nat.shiftLeft 1 32861)), 0, ((Nat.shiftLeft 1 1460) ||| (Nat.shiftLeft 1 21239) ||| (Nat.shiftLeft 1 28809)), 0, 0, ((Nat.shiftLeft 1 18330)), ((Nat.shiftLeft 1 2397)), 0, ((Nat.shiftLeft 1 11027)), ((Nat.shiftLeft 1 18664)), 0], [⟨(some 2), 3826, 10, false, 3387⟩, ⟨(some 3), 4329, 13, true, 47⟩, ⟨(some 4), 2002, 0, false, 2002⟩, ⟨(some 5), 21573, 4, true, 6425⟩, ⟨(some 6), 26600, 10, true, 6812⟩, ⟨(some 7), 6434, 8, true, 1406⟩, ⟨(some 8), 805, 0, true, 763⟩], 0x400040001000800000024000018008000041100000000000004030000004088⟩, 0⟩,
  ⟨⟨1402, 0, []⟩, ⟨1402, #v[((Nat.shiftLeft 1 2042)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19153)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17241)), 0, ((Nat.shiftLeft 1 30345)), 0], [⟨(some 1), 15802, 11, false, 1406⟩, ⟨(some 3), 4330, 13, false, 51⟩, ⟨(some 8), 809, 0, true, 765⟩], 0x10002000000000000000000000000000010000000000000000000000000010⟩, 0⟩,
  ⟨⟨1403, 0, []⟩, ⟨1403, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21237)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 808, 0, true, 760⟩], 0x1000000000000000000000000000⟩, 0⟩,
  ⟨⟨1406, 0, []⟩, ⟨1406, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17912)), 0, 0, ((Nat.shiftLeft 1 620)), 0, ((Nat.shiftLeft 1 22094)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3839, 10, false, 1257⟩, ⟨(some 3), 4334, 13, true, 61⟩, ⟨(some 5), 21565, 3, true, 3569⟩], 0x1000002000000080000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1408, 0, []⟩, ⟨1408, #v[0, 0, 0, ((Nat.shiftLeft 1 21467)), 0, 0, 0, ((Nat.shiftLeft 1 34656)), ((Nat.shiftLeft 1 14610)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1015, 0, false, 1015⟩, ⟨(some 8), 803, 0, false, 803⟩], 0x20040000000040000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_51_checked : mhnbReplayRows12_51.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_51_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_51 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_51_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
