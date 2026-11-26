module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_55 : List RawMixedReplayRow := [
  ⟨⟨6442, 0, []⟩, ⟨6442, #v[0, ((Nat.shiftLeft 1 1742)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33424)), ((Nat.shiftLeft 1 1742)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 8865, 3, true, 6273⟩, ⟨(some 8), 36089, 5, false, 16292⟩], 0x10000800000000000000000000000000000000000000100000⟩, 0⟩,
  ⟨⟨6448, 0, []⟩, ⟨6448, #v[0, 0, ((Nat.shiftLeft 1 16300) ||| (Nat.shiftLeft 1 21113)), ((Nat.shiftLeft 1 13753)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28676)), 0, ((Nat.shiftLeft 1 16300)), 0, 0, 0, 0, 0], [⟨(some 0), 6055, 9, true, 5337⟩, ⟨(some 1), 10773, 2, false, 1431⟩, ⟨(some 9), 7827, 11, true, 6229⟩], 0x100000400000000000000000000000000000000000501000000⟩, 0⟩,
  ⟨⟨6452, 0, []⟩, ⟨6452, #v[0, 0, ((Nat.shiftLeft 1 5969)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 26613, 14, false, 12929⟩], 0x40000000⟩, 0⟩,
  ⟨⟨6453, 0, []⟩, ⟨6453, #v[0, 0, 0, ((Nat.shiftLeft 1 14099)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 21561, 10, false, 8565⟩], 0x10000000000⟩, 0⟩,
  ⟨⟨6617, 0, []⟩, ⟨6617, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19689)), 0, 0, 0, ((Nat.shiftLeft 1 16499)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1371))], [⟨(some 2), 5852, 0, false, 5852⟩, ⟨(some 5), 1720, 10, true, 1288⟩, ⟨(some 7), 26776, 1, false, 5848⟩], 0x10000000000000000000000000000000200000000000800000000000000000000⟩, 0⟩,
  ⟨⟨6620, 0, []⟩, ⟨6620, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7002)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 9233, 6, true, 6117⟩], 0x200000000000000000000⟩, 0⟩,
  ⟨⟨6635, 0, []⟩, ⟨6635, #v[0, 0, 0, ((Nat.shiftLeft 1 6848)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10955, 8, false, 6903⟩], 0x800000000⟩, 0⟩,
  ⟨⟨6640, 0, []⟩, ⟨6640, #v[((Nat.shiftLeft 1 39956)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35769)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35769)), 0, 0], [⟨(some 0), 6703, 3, false, 5271⟩, ⟨(some 7), 26825, 7, true, 6785⟩], 0x800000000000000000000000000200000000000000000000000000000002⟩, 0⟩
]

private theorem mhnbReplayRows11_55_checked : mhnbReplayRows11_55.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_55_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_55 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_55_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
