module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_24 : List RawMixedReplayRow := [
  ⟨⟨887, 0, []⟩, ⟨887, #v[0, ((Nat.shiftLeft 1 20267)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15448)), ((Nat.shiftLeft 1 12944)), 0, ((Nat.shiftLeft 1 20267)), 0, 0, ((Nat.shiftLeft 1 20267)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 940, 4, true, 63⟩, ⟨(some 4), 2078, 0, false, 2078⟩], 0x2000000010000400800000000000001000⟩, 0⟩,
  ⟨⟨895, 0, []⟩, ⟨895, #v[((Nat.shiftLeft 1 817)), 0, 0, ((Nat.shiftLeft 1 1368)), 0, ((Nat.shiftLeft 1 1368) ||| (Nat.shiftLeft 1 34833)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34833)), 0, 0, 0, ((Nat.shiftLeft 1 1368)), 0, 0, 0, ((Nat.shiftLeft 1 8909)), ((Nat.shiftLeft 1 1368)), ((Nat.shiftLeft 1 1368)), 0, 0, 0], [⟨(some 2), 3662, 6, false, 1236⟩, ⟨(some 7), 5911, 9, true, 5193⟩, ⟨(some 8), 1103, 0, false, 1103⟩], 0x82008000000000002000000000020000000000000400001000000008⟩, 0⟩,
  ⟨⟨896, 0, []⟩, ⟨896, #v[((Nat.shiftLeft 1 5376)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39791)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12554)), 0, ((Nat.shiftLeft 1 5376)), 0], [⟨(some 5), 21002, 9, true, 824⟩, ⟨(some 6), 26090, 8, false, 1089⟩], 0x200000400000000000000000000000000000000400000000000000000000080⟩, 0⟩,
  ⟨⟨897, 0, []⟩, ⟨897, #v[((Nat.shiftLeft 1 17272)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10631)), 0, 0, 0, ((Nat.shiftLeft 1 13367) ||| (Nat.shiftLeft 1 35772)), ((Nat.shiftLeft 1 35772)), 0, ((Nat.shiftLeft 1 3578)), 0, 0, ((Nat.shiftLeft 1 15637) ||| (Nat.shiftLeft 1 29135)), 0, 0, 0, ((Nat.shiftLeft 1 13367)), 0, 0], [⟨(some 0), 924, 0, false, 924⟩, ⟨(some 8), 1100, 0, false, 1100⟩, ⟨(some 9), 32571, 5, false, 7880⟩], 0x1000000000020100000100000002404000000000040000000000000000002⟩, 0⟩,
  ⟨⟨900, 0, []⟩, ⟨900, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20165)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29439)), 0, 0, ((Nat.shiftLeft 1 36521)), 0, ((Nat.shiftLeft 1 29526) ||| (Nat.shiftLeft 1 30934))], [⟨(some 4), 2107, 10, false, 1430⟩, ⟨(some 5), 21014, 9, false, 1430⟩], 0x80000100000000800000000000000020000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨901, 0, []⟩, ⟨901, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37342)), 0, 0, ((Nat.shiftLeft 1 35791)), 0, 0, 0, 0], [⟨(some 2), 3668, 7, false, 2227⟩], 0x100000000800000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨902, 0, []⟩, ⟨902, #v[0, ((Nat.shiftLeft 1 36668)), 0, ((Nat.shiftLeft 1 10843) ||| (Nat.shiftLeft 1 10872)), 0, ((Nat.shiftLeft 1 10843) ||| (Nat.shiftLeft 1 16778) ||| (Nat.shiftLeft 1 27408)), ((Nat.shiftLeft 1 38277)), ((Nat.shiftLeft 1 27411)), 0, ((Nat.shiftLeft 1 38277)), ((Nat.shiftLeft 1 25060)), 0, ((Nat.shiftLeft 1 36668)), ((Nat.shiftLeft 1 13330) ||| (Nat.shiftLeft 1 33354)), ((Nat.shiftLeft 1 27411)), ((Nat.shiftLeft 1 38277)), ((Nat.shiftLeft 1 10843)), 0, 0, ((Nat.shiftLeft 1 10872) ||| (Nat.shiftLeft 1 18630) ||| (Nat.shiftLeft 1 27411)), 0, 0, ((Nat.shiftLeft 1 15283) ||| (Nat.shiftLeft 1 24153)), 0], [⟨(some 1), 15302, 2, true, 975⟩, ⟨(some 8), 1095, 1, true, 971⟩, ⟨(some 9), 32580, 6, false, 1165⟩], 0x810000008080000020080100300200000802000008010030000040800100000⟩, 0⟩,
  ⟨⟨904, 0, []⟩, ⟨904, #v[0, ((Nat.shiftLeft 1 938)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36126)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23578) ||| (Nat.shiftLeft 1 34899)), 0, 0], [⟨(some 4), 2109, 10, false, 1433⟩, ⟨(some 5), 21017, 1, true, 5801⟩, ⟨(some 8), 1092, 15, true, 148⟩], 0x1100000000000000000000000000040000000000000000000000000020000⟩, 0⟩
]

private theorem mhnbReplayRows12_24_checked : mhnbReplayRows12_24.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_24_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_24 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_24_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
