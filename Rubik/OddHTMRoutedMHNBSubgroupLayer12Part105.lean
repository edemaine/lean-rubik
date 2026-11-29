module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_105 : List RawMixedReplayRow := [
  ⟨⟨6274, 0, []⟩, ⟨6274, #v[0, 0, 0, ((Nat.shiftLeft 1 9538)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26565)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28036)), ((Nat.shiftLeft 1 162)), 0, 0, ((Nat.shiftLeft 1 10294)), 0, ((Nat.shiftLeft 1 22443))], [⟨(some 1), 10595, 2, false, 1839⟩, ⟨(some 7), 26452, 8, false, 1916⟩, ⟨(some 8), 36507, 7, false, 6149⟩, ⟨(some 9), 7474, 14, false, 2027⟩], 0x400000020000000110000000000000000800000000000000000000020000000000⟩, 0⟩,
  ⟨⟨6275, 0, []⟩, ⟨6275, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31192)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6231, 0, false, 6231⟩], 0x4000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6279, 0, []⟩, ⟨6279, #v[0, ((Nat.shiftLeft 1 9312) ||| (Nat.shiftLeft 1 19720) ||| (Nat.shiftLeft 1 40303)), ((Nat.shiftLeft 1 15848)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20584)), 0, 0, 0, ((Nat.shiftLeft 1 21765)), 0, 0, ((Nat.shiftLeft 1 1580) ||| (Nat.shiftLeft 1 40303)), ((Nat.shiftLeft 1 10394)), ((Nat.shiftLeft 1 28339)), 0, 0, 0, 0], [⟨(some 0), 6227, 0, false, 6227⟩, ⟨(some 1), 10587, 11, false, 1915⟩, ⟨(some 2), 9280, 11, true, 8560⟩, ⟨(some 4), 6508, 7, true, 160⟩, ⟨(some 5), 1249, 4, true, 188⟩], 0x100081000000008000000000080000000000000000000010013000⟩, 0⟩,
  ⟨⟨6280, 0, []⟩, ⟨6280, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 12889)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6223, 0, false, 6223⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨6284, 0, []⟩, ⟨6284, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2652)), 0, 0, 0, 0, 0], [⟨(some 4), 6518, 9, false, 1435⟩], 0x800000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6285, 0, []⟩, ⟨6285, #v[0, ((Nat.shiftLeft 1 13335)), ((Nat.shiftLeft 1 12110)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15968)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34204) ||| (Nat.shiftLeft 1 38842)), ((Nat.shiftLeft 1 15968)), ((Nat.shiftLeft 1 30728) ||| (Nat.shiftLeft 1 30756)), 0, 0, ((Nat.shiftLeft 1 15968)), 0, 0, ((Nat.shiftLeft 1 12110) ||| (Nat.shiftLeft 1 13335))], [⟨(some 1), 10606, 2, false, 1141⟩, ⟨(some 2), 9267, 14, false, 7669⟩, ⟨(some 7), 26468, 7, false, 7867⟩], 0x210000000040000000400420000000000000000000040000000000000040080000⟩, 0⟩,
  ⟨⟨6287, 0, []⟩, ⟨6287, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 320)), ((Nat.shiftLeft 1 14033)), 0, ((Nat.shiftLeft 1 6707)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6707) ||| (Nat.shiftLeft 1 21441) ||| (Nat.shiftLeft 1 24260)), 0, 0, ((Nat.shiftLeft 1 24260)), ((Nat.shiftLeft 1 24260)), 0, 0, ((Nat.shiftLeft 1 3473))], [⟨(some 2), 9269, 11, true, 9043⟩, ⟨(some 4), 6521, 7, true, 1841⟩, ⟨(some 5), 1266, 0, false, 1266⟩, ⟨(some 7), 26467, 7, false, 7148⟩], 0x40000000200400000002800000000000000000000002000001004000000000000⟩, 0⟩,
  ⟨⟨6295, 0, []⟩, ⟨6295, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 11765)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19683)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11765) ||| (Nat.shiftLeft 1 23797)), 0, ((Nat.shiftLeft 1 22307) ||| (Nat.shiftLeft 1 23797))], [⟨(some 0), 6208, 0, false, 6208⟩, ⟨(some 1), 10623, 2, true, 947⟩], 0xc000030000000000000000000000004000000000000000000000400000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_105_checked : mhnbReplayRows12_105.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_105_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_105 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_105_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
