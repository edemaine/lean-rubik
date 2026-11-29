module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_25 : List RawMixedReplayRow := [
  ⟨⟨907, 0, []⟩, ⟨907, #v[0, 0, 0, ((Nat.shiftLeft 1 29723)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1091, 0, false, 1091⟩], 0x40000000000⟩, 0⟩,
  ⟨⟨909, 0, []⟩, ⟨909, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 34632)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30513)), 0, ((Nat.shiftLeft 1 26705)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 913, 8, false, 171⟩, ⟨(some 1), 15309, 11, false, 1005⟩, ⟨(some 9), 32588, 7, true, 6452⟩], 0x40000000800000000000000000000000000400000000000⟩, 0⟩,
  ⟨⟨911, 0, []⟩, ⟨911, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20762)), ((Nat.shiftLeft 1 38967)), ((Nat.shiftLeft 1 31295)), 0, ((Nat.shiftLeft 1 38967)), ((Nat.shiftLeft 1 38967)), 0, 0, ((Nat.shiftLeft 1 31295)), ((Nat.shiftLeft 1 28923)), 0, 0, ((Nat.shiftLeft 1 34669)), 0, 0], [⟨(some 2), 3654, 6, false, 1224⟩, ⟨(some 4), 2102, 10, false, 2078⟩, ⟨(some 5), 21019, 3, false, 907⟩, ⟨(some 7), 5927, 0, false, 5927⟩], 0x100000001001000000002080000080020200000000000000000000000000⟩, 0⟩,
  ⟨⟨919, 0, []⟩, ⟨919, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 953)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28869)), 0, ((Nat.shiftLeft 1 2294))], [⟨(some 8), 1166, 0, false, 1166⟩, ⟨(some 9), 32601, 13, false, 6081⟩], 0x800001000000000000000000000000400000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨920, 0, []⟩, ⟨920, #v[((Nat.shiftLeft 1 3011)), 0, ((Nat.shiftLeft 1 36501)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29783)), 0, ((Nat.shiftLeft 1 9067))], [⟨(some 0), 901, 0, false, 901⟩, ⟨(some 1), 15320, 11, false, 1438⟩, ⟨(some 3), 4811, 15, true, 958⟩, ⟨(some 8), 1168, 0, false, 1168⟩], 0x8001000000000000000000000000000000000000000000000000000000800010⟩, 0⟩,
  ⟨⟨921, 0, []⟩, ⟨921, #v[0, 0, ((Nat.shiftLeft 1 18760)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18760)), 0, ((Nat.shiftLeft 1 18760)), 0, ((Nat.shiftLeft 1 9467)), 0, 0, 0, ((Nat.shiftLeft 1 18760)), ((Nat.shiftLeft 1 14073)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14569) ||| (Nat.shiftLeft 1 18760))], [⟨(some 0), 900, 0, false, 900⟩, ⟨(some 1), 15321, 11, false, 1439⟩, ⟨(some 2), 3705, 7, false, 2267⟩], 0xc000000000000080100000000004000004000010000000000000000000800000⟩, 0⟩,
  ⟨⟨922, 0, []⟩, ⟨922, #v[0, 0, ((Nat.shiftLeft 1 4567) ||| (Nat.shiftLeft 1 6121)), ((Nat.shiftLeft 1 17342) ||| (Nat.shiftLeft 1 17906)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28719)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6121)), ((Nat.shiftLeft 1 1430)), 0, ((Nat.shiftLeft 1 4662)), 0, 0], [⟨(some 0), 902, 0, false, 902⟩, ⟨(some 8), 1165, 0, false, 1165⟩, ⟨(some 9), 32603, 13, false, 6087⟩], 0x1000008008000000000000000000000000002000000000000080480000000⟩, 0⟩,
  ⟨⟨924, 0, []⟩, ⟨924, #v[((Nat.shiftLeft 1 3368)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1195)), 0, ((Nat.shiftLeft 1 3368)), ((Nat.shiftLeft 1 26511)), 0, ((Nat.shiftLeft 1 26006)), ((Nat.shiftLeft 1 22085)), 0, 0, ((Nat.shiftLeft 1 1195)), 0, 0, 0, ((Nat.shiftLeft 1 3368)), 0, ((Nat.shiftLeft 1 1195)), 0, ((Nat.shiftLeft 1 1157))], [⟨(some 0), 897, 0, false, 897⟩, ⟨(some 1), 15324, 12, true, 65⟩, ⟨(some 2), 3708, 10, true, 1465⟩, ⟨(some 8), 1173, 0, false, 1173⟩, ⟨(some 9), 32592, 12, false, 2211⟩], 0x400002000000100000000000400000004800002000080000080000000000000008⟩, 0⟩
]

private theorem mhnbReplayRows12_25_checked : mhnbReplayRows12_25.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_25_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_25 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_25_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
