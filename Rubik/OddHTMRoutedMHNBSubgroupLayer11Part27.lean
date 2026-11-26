module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_27 : List RawMixedReplayRow := [
  ⟨⟨1884, 0, []⟩, ⟨1884, #v[((Nat.shiftLeft 1 30659)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30659)), 0, 0, ((Nat.shiftLeft 1 30659)), 0, ((Nat.shiftLeft 1 21946) ||| (Nat.shiftLeft 1 30659)), 0, 0, ((Nat.shiftLeft 1 30659)), ((Nat.shiftLeft 1 30659)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21946)), 0, 0, 0, 0], [⟨(some 3), 3976, 10, true, 2068⟩, ⟨(some 6), 27072, 4, true, 2068⟩], 0x1000000000000020008000000240000100000000800000000000010⟩, 0⟩,
  ⟨⟨1885, 0, []⟩, ⟨1885, #v[((Nat.shiftLeft 1 6333)), 0, ((Nat.shiftLeft 1 1235)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11449)), 0, ((Nat.shiftLeft 1 36840)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27982)), 0, 0, 0, ((Nat.shiftLeft 1 27982)), 0, 0, ((Nat.shiftLeft 1 25256))], [⟨(some 0), 1976, 6, false, 1142⟩, ⟨(some 1), 17001, 5, false, 6119⟩, ⟨(some 5), 21795, 10, false, 5391⟩, ⟨(some 8), 3092, 0, false, 3092⟩, ⟨(some 9), 32127, 3, false, 7913⟩], 0x400000004000000000040000000000000000100000040000000000000000800004⟩, 0⟩,
  ⟨⟨1886, 0, []⟩, ⟨1886, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24961)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24961)), ((Nat.shiftLeft 1 11622)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26992))], [⟨(some 1), 16998, 9, true, 2587⟩, ⟨(some 3), 3975, 10, false, 2638⟩, ⟨(some 6), 27074, 4, true, 2158⟩], 0x8000000000000100800000000000000000000000000002000000000000000000⟩, 0⟩,
  ⟨⟨1891, 0, []⟩, ⟨1891, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15960)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17013, 11, false, 6405⟩], 0x200000000000000⟩, 0⟩,
  ⟨⟨1894, 0, []⟩, ⟨1894, #v[0, ((Nat.shiftLeft 1 34162)), 0, ((Nat.shiftLeft 1 3086) ||| (Nat.shiftLeft 1 3392)), ((Nat.shiftLeft 1 34162)), ((Nat.shiftLeft 1 3792)), ((Nat.shiftLeft 1 34162)), 0, ((Nat.shiftLeft 1 19753)), ((Nat.shiftLeft 1 34162)), 0, ((Nat.shiftLeft 1 34162)), ((Nat.shiftLeft 1 34162)), ((Nat.shiftLeft 1 3392)), ((Nat.shiftLeft 1 14754) ||| (Nat.shiftLeft 1 19753)), ((Nat.shiftLeft 1 34162)), ((Nat.shiftLeft 1 796) ||| (Nat.shiftLeft 1 19753)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9370)), ((Nat.shiftLeft 1 30042)), ((Nat.shiftLeft 1 34162))], [⟨(some 0), 1973, 10, false, 161⟩, ⟨(some 3), 3966, 6, true, 386⟩, ⟨(some 4), 4743, 10, false, 1847⟩, ⟨(some 5), 21811, 3, false, 1385⟩, ⟨(some 6), 27093, 12, false, 7173⟩, ⟨(some 8), 3079, 10, false, 2743⟩], 0x40201000000000000003008004810020040000100100000800104004000010000⟩, 0⟩,
  ⟨⟨1895, 0, []⟩, ⟨1895, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3963)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2332)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3967, 10, false, 1194⟩, ⟨(some 6), 27092, 12, false, 6795⟩], 0x8000000000000001000000000000000000000⟩, 0⟩,
  ⟨⟨1919, 0, []⟩, ⟨1919, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 216)), ((Nat.shiftLeft 1 966)), 0, 0, ((Nat.shiftLeft 1 2257)), ((Nat.shiftLeft 1 19639)), 0, 0, ((Nat.shiftLeft 1 17038)), ((Nat.shiftLeft 1 19322)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34446)), 0, 0, 0, 0], [⟨(some 2), 1086, 5, true, 162⟩, ⟨(some 3), 4023, 0, true, 2387⟩, ⟨(some 4), 4774, 10, false, 2614⟩, ⟨(some 5), 21817, 12, false, 1999⟩, ⟨(some 7), 6827, 14, false, 6351⟩], 0x2000000000000004010000000020200000001008000000000000000⟩, 0⟩,
  ⟨⟨1926, 0, []⟩, ⟨1926, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30416)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17118, 9, true, 3023⟩], 0x80000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_27_checked : mhnbReplayRows11_27.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_27_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_27 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_27_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
