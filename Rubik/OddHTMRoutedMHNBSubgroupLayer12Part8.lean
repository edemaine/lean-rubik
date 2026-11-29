module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_8 : List RawMixedReplayRow := [
  ⟨⟨188, 0, []⟩, ⟨188, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4080)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2516)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 665, 11, false, 329⟩, ⟨(some 7), 8085, 0, false, 8085⟩], 0x20000000000002000000000000000000000⟩, 0⟩,
  ⟨⟨190, 0, []⟩, ⟨190, #v[0, 0, 0, ((Nat.shiftLeft 1 7)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12278)), 0, 0, 0, ((Nat.shiftLeft 1 33923) ||| (Nat.shiftLeft 1 36728)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 197, 0, false, 197⟩, ⟨(some 4), 663, 11, false, 323⟩, ⟨(some 8), 4702, 15, true, 1362⟩], 0x100000000000100000000000000000400000000⟩, 0⟩,
  ⟨⟨191, 0, []⟩, ⟨191, #v[0, ((Nat.shiftLeft 1 704)), ((Nat.shiftLeft 1 704) ||| (Nat.shiftLeft 1 23833)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11699)), ((Nat.shiftLeft 1 704)), ((Nat.shiftLeft 1 704)), 0, 0, 0, 0, 0], [⟨(some 0), 196, 0, false, 196⟩, ⟨(some 1), 16031, 3, false, 5925⟩, ⟨(some 2), 54, 0, true, 30⟩, ⟨(some 9), 30427, 2, true, 1258⟩], 0x10000100800000000000000000000000000000000000001801000⟩, 0⟩,
  ⟨⟨193, 0, []⟩, ⟨193, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3220)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19134)), 0, 0, 0], [⟨(some 2), 97, 10, false, 73⟩, ⟨(some 9), 30445, 2, false, 309⟩], 0x80000000000000000000400000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨196, 0, []⟩, ⟨196, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17230)), 0, 0, 0, 0, 0], [⟨(some 9), 30448, 11, true, 904⟩], 0x10000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨197, 0, []⟩, ⟨197, #v[((Nat.shiftLeft 1 3900)), 0, 0, ((Nat.shiftLeft 1 763) ||| (Nat.shiftLeft 1 21663)), 0, 0, 0, ((Nat.shiftLeft 1 36910)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5777))], [⟨(some 2), 101, 10, false, 51⟩, ⟨(some 4), 698, 11, false, 210⟩, ⟨(some 8), 4756, 10, false, 454⟩], 0x40000000000000000000000000000000000000000000400000000041000000200⟩, 0⟩,
  ⟨⟨198, 0, []⟩, ⟨198, #v[((Nat.shiftLeft 1 9369) ||| (Nat.shiftLeft 1 11823)), ((Nat.shiftLeft 1 23118) ||| (Nat.shiftLeft 1 23560)), ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 33424)), ((Nat.shiftLeft 1 11823) ||| (Nat.shiftLeft 1 16523)), ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 33424)), ((Nat.shiftLeft 1 34578) ||| (Nat.shiftLeft 1 38407)), ((Nat.shiftLeft 1 4582) ||| (Nat.shiftLeft 1 23118) ||| (Nat.shiftLeft 1 35242)), 0, 0, ((Nat.shiftLeft 1 4582) ||| (Nat.shiftLeft 1 10186) ||| (Nat.shiftLeft 1 27651)), 0, 0, ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 23118)), ((Nat.shiftLeft 1 34578)), ((Nat.shiftLeft 1 16523) ||| (Nat.shiftLeft 1 38407)), ((Nat.shiftLeft 1 23118) ||| (Nat.shiftLeft 1 27651)), 0, 0, ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 23118)), ((Nat.shiftLeft 1 4938) ||| (Nat.shiftLeft 1 9369) ||| (Nat.shiftLeft 1 38407)), ((Nat.shiftLeft 1 38407)), ((Nat.shiftLeft 1 8213) ||| (Nat.shiftLeft 1 13782) ||| (Nat.shiftLeft 1 23118)), 0, ((Nat.shiftLeft 1 35242) ||| (Nat.shiftLeft 1 38588))], [⟨(some 2), 102, 0, false, 102⟩, ⟨(some 4), 703, 11, false, 199⟩, ⟨(some 5), 22512, 3, false, 2263⟩, ⟨(some 7), 8112, 8, false, 2647⟩, ⟨(some 8), 4766, 10, true, 3092⟩, ⟨(some 9), 30440, 11, true, 874⟩], 0x28000090200c001800000001180100060000000b000000018300020c0010210600⟩, 0⟩,
  ⟨⟨199, 0, []⟩, ⟨199, #v[0, 0, 0, ((Nat.shiftLeft 1 3396)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3396)), 0, ((Nat.shiftLeft 1 9880)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3396)), 0, 0, ((Nat.shiftLeft 1 3396)), 0], [⟨(some 0), 184, 0, false, 184⟩, ⟨(some 8), 4767, 10, true, 3569⟩], 0x8000000040000000000000000000000800000020000000000000400000000⟩, 0⟩
]

private theorem mhnbReplayRows12_8_checked : mhnbReplayRows12_8.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_8_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_8 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
