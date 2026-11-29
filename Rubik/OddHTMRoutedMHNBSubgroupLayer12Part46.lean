module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_46 : List RawMixedReplayRow := [
  ⟨⟨1303, 0, []⟩, ⟨1303, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18226)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18226)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8624))], [⟨(some 0), 1120, 0, false, 1120⟩, ⟨(some 2), 4207, 15, false, 1182⟩], 0x4000000000000200000000000000008000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1309, 0, []⟩, ⟨1309, #v[0, ((Nat.shiftLeft 1 9776) ||| (Nat.shiftLeft 1 12330) ||| (Nat.shiftLeft 1 36383)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1112, 0, false, 1112⟩, ⟨(some 8), 1292, 0, false, 1292⟩, ⟨(some 9), 32977, 12, true, 2357⟩], 0x301000⟩, 0⟩,
  ⟨⟨1310, 0, []⟩, ⟨1310, #v[0, ((Nat.shiftLeft 1 30449)), ((Nat.shiftLeft 1 3793) ||| (Nat.shiftLeft 1 24301)), 0, ((Nat.shiftLeft 1 3793) ||| (Nat.shiftLeft 1 21836)), 0, ((Nat.shiftLeft 1 3793)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3793) ||| (Nat.shiftLeft 1 21836)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3793))], [⟨(some 0), 1114, 0, false, 1114⟩, ⟨(some 4), 1526, 9, false, 924⟩, ⟨(some 5), 21456, 3, false, 3402⟩], 0x4000000000001080000000000000000000000000000000080002200008810000⟩, 0⟩,
  ⟨⟨1311, 0, []⟩, ⟨1311, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29300)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9041)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32979, 15, false, 7118⟩], 0x80000000000000002000000000000000000000000000⟩, 0⟩,
  ⟨⟨1313, 0, []⟩, ⟨1313, #v[0, 0, ((Nat.shiftLeft 1 616) ||| (Nat.shiftLeft 1 36207)), 0, 0, ((Nat.shiftLeft 1 21654)), 0, ((Nat.shiftLeft 1 39832)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 952)), 0, ((Nat.shiftLeft 1 35574)), 0, 0, 0], [⟨(some 0), 1110, 9, false, 326⟩, ⟨(some 4), 1529, 0, false, 1529⟩, ⟨(some 7), 6347, 0, false, 6347⟩, ⟨(some 8), 1290, 3, false, 811⟩], 0x200004000000000000000000000000000004000000100000008000000⟩, 0⟩,
  ⟨⟨1316, 0, []⟩, ⟨1316, #v[((Nat.shiftLeft 1 3377) ||| (Nat.shiftLeft 1 19515)), 0, ((Nat.shiftLeft 1 15205) ||| (Nat.shiftLeft 1 23140)), ((Nat.shiftLeft 1 2900) ||| (Nat.shiftLeft 1 11535)), 0, 0, 0, ((Nat.shiftLeft 1 2900) ||| (Nat.shiftLeft 1 22366)), ((Nat.shiftLeft 1 11382)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16433)), ((Nat.shiftLeft 1 3377)), 0, 0, ((Nat.shiftLeft 1 15205)), 0, ((Nat.shiftLeft 1 2900)), 0, 0, 0, 0], [⟨(some 0), 1104, 9, true, 386⟩, ⟨(some 7), 6355, 3, true, 2025⟩, ⟨(some 9), 32999, 15, false, 7913⟩], 0x40020000000100200000000000001008040000000080500800400⟩, 0⟩,
  ⟨⟨1317, 0, []⟩, ⟨1317, #v[0, 0, 0, ((Nat.shiftLeft 1 744) ||| (Nat.shiftLeft 1 980)), 0, ((Nat.shiftLeft 1 744)), 0, ((Nat.shiftLeft 1 744)), ((Nat.shiftLeft 1 744) ||| (Nat.shiftLeft 1 3407)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 744)), 0, 0, 0, 0, ((Nat.shiftLeft 1 744)), 0, 0, ((Nat.shiftLeft 1 744)), 0], [⟨(some 3), 4456, 10, true, 1930⟩, ⟨(some 6), 26518, 8, true, 7796⟩], 0x200000000200000000000004000000000000000800200000800010000000000⟩, 0⟩,
  ⟨⟨1319, 0, []⟩, ⟨1319, #v[0, 0, 0, ((Nat.shiftLeft 1 29061)), 0, 0, 0, ((Nat.shiftLeft 1 29061) ||| (Nat.shiftLeft 1 36113)), ((Nat.shiftLeft 1 29117)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29061)), 0, 0, 0, 0], [⟨(some 4), 1535, 13, true, 1497⟩, ⟨(some 5), 21474, 3, true, 3476⟩], 0x800000000000000000000000000000200c00000000004000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_46_checked : mhnbReplayRows12_46.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_46_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_46 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_46_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
