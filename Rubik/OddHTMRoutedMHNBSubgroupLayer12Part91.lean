module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_91 : List RawMixedReplayRow := [
  ⟨⟨5511, 0, []⟩, ⟨5511, #v[0, 0, 0, ((Nat.shiftLeft 1 33557)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33540)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38170)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 25549, 2, false, 2357⟩, ⟨(some 8), 39830, 8, true, 5795⟩, ⟨(some 9), 9109, 6, true, 7675⟩], 0x40000000000001000000000000000080000000000⟩, 0⟩,
  ⟨⟨5519, 0, []⟩, ⟨5519, #v[0, 0, ((Nat.shiftLeft 1 104)), 0, 0, ((Nat.shiftLeft 1 20235)), 0, ((Nat.shiftLeft 1 21263) ||| (Nat.shiftLeft 1 26448)), 0, 0, 0, ((Nat.shiftLeft 1 104) ||| (Nat.shiftLeft 1 4206) ||| (Nat.shiftLeft 1 14003)), 0, 0, ((Nat.shiftLeft 1 21263)), ((Nat.shiftLeft 1 25682)), 0, ((Nat.shiftLeft 1 104) ||| (Nat.shiftLeft 1 38620)), ((Nat.shiftLeft 1 7629)), 0, ((Nat.shiftLeft 1 26448)), 0, ((Nat.shiftLeft 1 20235)), ((Nat.shiftLeft 1 16948) ||| (Nat.shiftLeft 1 34121))], [⟨(some 1), 11983, 4, false, 6869⟩, ⟨(some 2), 5406, 5, true, 145⟩, ⟨(some 3), 5463, 11, false, 5195⟩, ⟨(some 6), 23395, 12, true, 5195⟩, ⟨(some 7), 25555, 2, false, 2381⟩, ⟨(some 8), 39823, 8, true, 5195⟩, ⟨(some 9), 9115, 15, false, 9029⟩], 0x408400002000000230000020004000000c10000000005000000400000100000000⟩, 0⟩,
  ⟨⟨5622, 0, []⟩, ⟨5622, #v[0, 0, 0, ((Nat.shiftLeft 1 8800)), 0, ((Nat.shiftLeft 1 8800)), 0, 0, ((Nat.shiftLeft 1 8800)), 0, ((Nat.shiftLeft 1 8800) ||| (Nat.shiftLeft 1 36463)), 0, 0, ((Nat.shiftLeft 1 8800) ||| (Nat.shiftLeft 1 36463)), ((Nat.shiftLeft 1 8800)), 0, 0, ((Nat.shiftLeft 1 20307)), 0, ((Nat.shiftLeft 1 8800) ||| (Nat.shiftLeft 1 36463)), 0, ((Nat.shiftLeft 1 20307)), ((Nat.shiftLeft 1 8800) ||| (Nat.shiftLeft 1 36463)), 0], [⟨(some 3), 5167, 0, false, 5167⟩, ⟨(some 8), 40198, 7, false, 5441⟩], 0x800080004000000800000080100000000800002000000010000040000000000⟩, 0⟩,
  ⟨⟨5623, 0, []⟩, ⟨5623, #v[0, ((Nat.shiftLeft 1 9880)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15549)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12372)), 0, 0, ((Nat.shiftLeft 1 36157)), 0, ((Nat.shiftLeft 1 3054))], [⟨(some 0), 5440, 0, false, 5440⟩, ⟨(some 5), 2737, 10, false, 2353⟩, ⟨(some 7), 25777, 2, false, 2353⟩, ⟨(some 8), 40199, 8, true, 6275⟩], 0x80001000000004000000000000000002000000000000000000000000000001000⟩, 0⟩,
  ⟨⟨5718, 0, []⟩, ⟨5718, #v[0, ((Nat.shiftLeft 1 1159)), ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 14865) ||| (Nat.shiftLeft 1 15463)), 0, ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 21487)), 0, ((Nat.shiftLeft 1 15463)), 0, 0, ((Nat.shiftLeft 1 1159)), 0, ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 14865) ||| (Nat.shiftLeft 1 15463)), ((Nat.shiftLeft 1 15463) ||| (Nat.shiftLeft 1 17478)), 0, 0, ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 14865) ||| (Nat.shiftLeft 1 15463)), 0, 0, ((Nat.shiftLeft 1 1159) ||| (Nat.shiftLeft 1 14865) ||| (Nat.shiftLeft 1 15463)), 0, 0, ((Nat.shiftLeft 1 17478)), 0, ((Nat.shiftLeft 1 15463) ||| (Nat.shiftLeft 1 17478) ||| (Nat.shiftLeft 1 21487))], [⟨(some 0), 5345, 0, false, 5345⟩, ⟨(some 1), 12199, 3, false, 5345⟩, ⟨(some 8), 40286, 0, true, 6392⟩, ⟨(some 9), 9322, 3, true, 6392⟩], 0xc080000200000180800000c0400000404c04001000000010000020000180900000⟩, 0⟩,
  ⟨⟨5787, 0, []⟩, ⟨5787, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9642) ||| (Nat.shiftLeft 1 35903)), 0, 0, ((Nat.shiftLeft 1 2096)), 0, 0, ((Nat.shiftLeft 1 468) ||| (Nat.shiftLeft 1 35903)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25676) ||| (Nat.shiftLeft 1 30432)), ((Nat.shiftLeft 1 13565)), 0, ((Nat.shiftLeft 1 25676)), 0], [⟨(some 1), 10227, 11, false, 1867⟩, ⟨(some 9), 7767, 5, false, 6927⟩], 0x10004008080000000000000002000000010000000080000000000000000000⟩, 0⟩,
  ⟨⟨5793, 0, []⟩, ⟨5793, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 846)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36731)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 9155, 8, false, 7163⟩, ⟨(some 5), 1011, 0, false, 1011⟩], 0x400000000000000080000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5795, 0, []⟩, ⟨5795, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10724)), 0, 0], [⟨(some 5), 1013, 0, false, 1013⟩], 0x200000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_91_checked : mhnbReplayRows12_91.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_91_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_91 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_91_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
