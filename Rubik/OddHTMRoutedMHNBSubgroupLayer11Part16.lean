module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_16 : List RawMixedReplayRow := [
  ⟨⟨1048, 0, []⟩, ⟨1048, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16134)), 0, 0, ((Nat.shiftLeft 1 16134)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4575, 10, true, 1138⟩, ⟨(some 6), 26008, 8, true, 12866⟩], 0x800000000800000000000000⟩, 0⟩,
  ⟨⟨1049, 0, []⟩, ⟨1049, #v[0, 0, 0, ((Nat.shiftLeft 1 27880)), 0, 0, 0, ((Nat.shiftLeft 1 27880)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27880)), 0, ((Nat.shiftLeft 1 27880)), 0, 0, ((Nat.shiftLeft 1 27880)), 0, 0, ((Nat.shiftLeft 1 27880)), ((Nat.shiftLeft 1 14809))], [⟨(some 7), 5848, 0, false, 5848⟩, ⟨(some 8), 1038, 0, false, 1038⟩], 0x200800000004000000020000080000000000000000004000000000040000000000⟩, 0⟩,
  ⟨⟨1050, 0, []⟩, ⟨1050, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2266)), 0, 0, ((Nat.shiftLeft 1 2266)), 0, ((Nat.shiftLeft 1 37399)), 0, 0, ((Nat.shiftLeft 1 2266) ||| (Nat.shiftLeft 1 37399)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37399)), 0, 0, ((Nat.shiftLeft 1 2266) ||| (Nat.shiftLeft 1 37399)), 0], [⟨(some 3), 4560, 10, false, 738⟩, ⟨(some 4), 1717, 10, true, 1291⟩, ⟨(some 5), 21330, 2, true, 9294⟩], 0x140000000400000000000000018000000080000100000000800000000000000⟩, 0⟩,
  ⟨⟨1057, 0, []⟩, ⟨1057, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2208)), ((Nat.shiftLeft 1 28360)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35826)), 0, 0, 0], [⟨(some 4), 1765, 10, true, 1411⟩, ⟨(some 7), 5863, 3, false, 5254⟩], 0x1000000000000000000000000000000000202000000000000000000000⟩, 0⟩,
  ⟨⟨1089, 0, []⟩, ⟨1089, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1541)), ((Nat.shiftLeft 1 5035)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5682)), 0, ((Nat.shiftLeft 1 5035)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15489, 11, false, 767⟩, ⟨(some 4), 1914, 5, false, 1348⟩, ⟨(some 9), 32763, 1, true, 2840⟩], 0x100000004000000000000000020002000000000000⟩, 0⟩,
  ⟨⟨1093, 0, []⟩, ⟨1093, #v[0, 0, ((Nat.shiftLeft 1 2551)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2619) ||| (Nat.shiftLeft 1 3280)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7088) ||| (Nat.shiftLeft 1 9996))], [⟨(some 0), 1208, 6, false, 182⟩, ⟨(some 1), 15493, 11, true, 747⟩, ⟨(some 8), 905, 0, false, 905⟩, ⟨(some 9), 32775, 1, true, 2747⟩], 0xc00000000000000000000000000000006000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨1100, 0, []⟩, ⟨1100, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3867)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4018, 0, true, 3766⟩], 0x800000000000⟩, 0⟩,
  ⟨⟨1109, 0, []⟩, ⟨1109, #v[0, ((Nat.shiftLeft 1 6206)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1318, 0, false, 1318⟩], 0x1000⟩, 0⟩
]

private theorem mhnbReplayRows11_16_checked : mhnbReplayRows11_16.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_16_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_16 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_16_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
