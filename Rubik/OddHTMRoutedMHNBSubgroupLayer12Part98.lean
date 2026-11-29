module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_98 : List RawMixedReplayRow := [
  ⟨⟨6065, 0, []⟩, ⟨6065, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26161)), 0, 0, 0, ((Nat.shiftLeft 1 13482)), ((Nat.shiftLeft 1 17120)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10384, 2, true, 861⟩, ⟨(some 6), 20920, 10, false, 6796⟩, ⟨(some 8), 36254, 1, true, 1229⟩], 0x8200000000008000000000000000000⟩, 0⟩,
  ⟨⟨6067, 0, []⟩, ⟨6067, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31426)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38069)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33674)), 0, ((Nat.shiftLeft 1 33674))], [⟨(some 1), 10391, 2, true, 1389⟩, ⟨(some 9), 7266, 14, false, 356⟩], 0x800002000000000000000000000000000000010000000000020000000000000000⟩, 0⟩,
  ⟨⟨6068, 0, []⟩, ⟨6068, #v[0, ((Nat.shiftLeft 1 9539)), 0, 0, 0, ((Nat.shiftLeft 1 31861) ||| (Nat.shiftLeft 1 38930)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3335) ||| (Nat.shiftLeft 1 25579) ||| (Nat.shiftLeft 1 38930)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6783, 0, false, 6783⟩, ⟨(some 9), 7271, 7, false, 2711⟩], 0x2000000000000000000000000000021000000000200000⟩, 0⟩,
  ⟨⟨6069, 0, []⟩, ⟨6069, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28372)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28372)), 0, 0, 0, 0], [⟨(some 3), 9649, 0, false, 9649⟩], 0x200000000000000008000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6079, 0, []⟩, ⟨6079, #v[0, 0, ((Nat.shiftLeft 1 15514)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7833)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6424, 0, false, 6424⟩, ⟨(some 8), 36328, 6, false, 12896⟩], 0x200000000000000000000000000000800000⟩, 0⟩,
  ⟨⟨6081, 0, []⟩, ⟨6081, #v[0, 0, 0, ((Nat.shiftLeft 1 36639)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36639)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36639)), 0, 0, 0, ((Nat.shiftLeft 1 21048)), 0, 0, 0, ((Nat.shiftLeft 1 21048)), 0, 0], [⟨(some 0), 6420, 0, false, 6420⟩, ⟨(some 2), 8983, 6, true, 7796⟩, ⟨(some 7), 26355, 4, true, 2097⟩], 0x10000000000100000000004000000000000080000000000020000000000⟩, 0⟩,
  ⟨⟨6083, 0, []⟩, ⟨6083, #v[0, 0, 0, ((Nat.shiftLeft 1 23572)), ((Nat.shiftLeft 1 27604)), 0, 0, ((Nat.shiftLeft 1 27587)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12402)), 0, ((Nat.shiftLeft 1 6892)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6423, 6, false, 6309⟩, ⟨(some 3), 9607, 15, true, 1316⟩, ⟨(some 4), 6752, 9, true, 903⟩, ⟨(some 7), 26357, 8, false, 1917⟩, ⟨(some 9), 7234, 7, true, 323⟩], 0x200008000000000000000000200000010080000000000⟩, 0⟩,
  ⟨⟨6087, 0, []⟩, ⟨6087, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9878)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12528)), 0, 0, ((Nat.shiftLeft 1 33462)), ((Nat.shiftLeft 1 23281)), 0, 0], [⟨(some 2), 8979, 15, false, 6932⟩, ⟨(some 7), 26365, 5, false, 6229⟩], 0x40080000000400000000000000000000000000004000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_98_checked : mhnbReplayRows12_98.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_98_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_98 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_98_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
