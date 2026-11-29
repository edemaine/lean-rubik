module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_31 : List RawMixedReplayRow := [
  ⟨⟨1011, 0, []⟩, ⟨1011, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18619)), ((Nat.shiftLeft 1 23188)), 0, 0, 0], [⟨(some 1), 15411, 11, false, 1027⟩, ⟨(some 9), 32451, 7, true, 1402⟩], 0x4000080000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1015, 0, []⟩, ⟨1015, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21336)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15960)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3890, 10, true, 752⟩, ⟨(some 7), 5785, 12, true, 3388⟩], 0x2000000000000000000004000000000000000000⟩, 0⟩,
  ⟨⟨1017, 0, []⟩, ⟨1017, #v[0, 0, ((Nat.shiftLeft 1 370)), 0, ((Nat.shiftLeft 1 7716)), 0, ((Nat.shiftLeft 1 36903)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6503)), ((Nat.shiftLeft 1 34302)), 0, ((Nat.shiftLeft 1 33716)), ((Nat.shiftLeft 1 36903)), 0, ((Nat.shiftLeft 1 36903)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28190) ||| (Nat.shiftLeft 1 36903))], [⟨(some 2), 3893, 10, true, 765⟩, ⟨(some 5), 21297, 9, true, 6237⟩, ⟨(some 7), 5787, 0, false, 5787⟩], 0x210000000000000000400001010000100200000000000004000000800002000000⟩, 0⟩,
  ⟨⟨1019, 0, []⟩, ⟨1019, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3219)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4353)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1006)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10187))], [⟨(some 8), 967, 0, false, 967⟩, ⟨(some 9), 32459, 7, true, 1169⟩], 0x400000000000000020000000000000000800000000000000000040000000000000⟩, 0⟩,
  ⟨⟨1028, 0, []⟩, ⟨1028, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 7226)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38134)), 0, ((Nat.shiftLeft 1 33511)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39526)), 0, 0], [⟨(some 8), 962, 6, false, 290⟩, ⟨(some 9), 32468, 7, true, 1412⟩], 0x1000000000000000000000000000800001000000000000040000000000000⟩, 0⟩,
  ⟨⟨1031, 0, []⟩, ⟨1031, #v[((Nat.shiftLeft 1 35379) ||| (Nat.shiftLeft 1 36364)), 0, 0, 0, ((Nat.shiftLeft 1 15076)), ((Nat.shiftLeft 1 35379) ||| (Nat.shiftLeft 1 36364)), 0, 0, 0, ((Nat.shiftLeft 1 12201) ||| (Nat.shiftLeft 1 30501)), 0, ((Nat.shiftLeft 1 13169)), ((Nat.shiftLeft 1 13169)), ((Nat.shiftLeft 1 35379)), 0, ((Nat.shiftLeft 1 12193) ||| (Nat.shiftLeft 1 24388)), ((Nat.shiftLeft 1 36364)), ((Nat.shiftLeft 1 11285) ||| (Nat.shiftLeft 1 32639)), ((Nat.shiftLeft 1 22308)), 0, 0, 0, 0, 0], [⟨(some 0), 1396, 10, true, 322⟩, ⟨(some 1), 15431, 11, false, 1017⟩, ⟨(some 8), 965, 0, false, 965⟩, ⟨(some 9), 32471, 7, true, 1161⟩], 0x10000100280400002002004001010000000000300200000000006⟩, 0⟩,
  ⟨⟨1032, 0, []⟩, ⟨1032, #v[((Nat.shiftLeft 1 3808)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15432, 12, true, 68⟩], 0x4⟩, 0⟩,
  ⟨⟨1034, 0, []⟩, ⟨1034, #v[0, ((Nat.shiftLeft 1 20761)), ((Nat.shiftLeft 1 20761)), 0, ((Nat.shiftLeft 1 12600)), ((Nat.shiftLeft 1 25780)), ((Nat.shiftLeft 1 20761) ||| (Nat.shiftLeft 1 35959)), 0, ((Nat.shiftLeft 1 25780)), ((Nat.shiftLeft 1 12600)), 0, ((Nat.shiftLeft 1 35959)), ((Nat.shiftLeft 1 12600)), ((Nat.shiftLeft 1 23365) ||| (Nat.shiftLeft 1 25061)), ((Nat.shiftLeft 1 34179)), ((Nat.shiftLeft 1 20761)), 0, ((Nat.shiftLeft 1 20761) ||| (Nat.shiftLeft 1 35959)), ((Nat.shiftLeft 1 35959)), ((Nat.shiftLeft 1 24545)), 0, ((Nat.shiftLeft 1 20761)), ((Nat.shiftLeft 1 23365)), ((Nat.shiftLeft 1 12600))], [⟨(some 2), 3950, 10, true, 1111⟩, ⟨(some 3), 4580, 10, true, 1386⟩, ⟨(some 4), 1709, 10, true, 1312⟩, ⟨(some 5), 21314, 6, true, 1111⟩, ⟨(some 6), 25994, 4, true, 1386⟩, ⟨(some 8), 1050, 0, false, 1050⟩, ⟨(some 9), 32474, 9, false, 1050⟩], 0x2020200000010803000000400200c010400000080800018000801000010200000⟩, 0⟩
]

private theorem mhnbReplayRows12_31_checked : mhnbReplayRows12_31.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_31_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_31 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_31_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
