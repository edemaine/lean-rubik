module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_18 : List RawMixedReplayRow := [
  ⟨⟨1142, 0, []⟩, ⟨1142, #v[((Nat.shiftLeft 1 8043) ||| (Nat.shiftLeft 1 24482)), 0, 0, ((Nat.shiftLeft 1 24482)), 0, 0, 0, ((Nat.shiftLeft 1 24482)), ((Nat.shiftLeft 1 24482)), 0, ((Nat.shiftLeft 1 31570)), 0, ((Nat.shiftLeft 1 27048)), 0, ((Nat.shiftLeft 1 24482) ||| (Nat.shiftLeft 1 34994)), ((Nat.shiftLeft 1 9896)), 0, ((Nat.shiftLeft 1 8360)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24482)), 0], [⟨(some 0), 1282, 0, false, 1282⟩, ⟨(some 1), 15542, 11, false, 874⟩, ⟨(some 2), 4055, 0, true, 2025⟩, ⟨(some 3), 4798, 0, true, 2074⟩, ⟨(some 6), 26316, 9, true, 2067⟩, ⟨(some 8), 950, 0, false, 950⟩, ⟨(some 9), 32796, 6, false, 1885⟩], 0x400000000000002000004a0000400000020000801000000000002000000018⟩, 0⟩,
  ⟨⟨1147, 0, []⟩, ⟨1147, #v[0, 0, ((Nat.shiftLeft 1 29736)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10349)), ((Nat.shiftLeft 1 10921)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6621)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10921)), 0, ((Nat.shiftLeft 1 14077))], [⟨(some 2), 4044, 6, false, 1836⟩, ⟨(some 8), 955, 0, false, 955⟩, ⟨(some 9), 32807, 7, true, 6213⟩], 0x800002000000000000000040000000000000002000080000000000000080000000⟩, 0⟩,
  ⟨⟨1148, 0, []⟩, ⟨1148, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15763)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15548, 11, false, 884⟩], 0x80000000000000000000⟩, 0⟩,
  ⟨⟨1163, 0, []⟩, ⟨1163, #v[0, 0, ((Nat.shiftLeft 1 8147)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1263, 0, false, 1263⟩], 0x800000⟩, 0⟩,
  ⟨⟨1164, 0, []⟩, ⟨1164, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20884)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4064, 10, false, 1135⟩], 0x8000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1172, 0, []⟩, ⟨1172, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1486))], [⟨(some 8), 925, 0, false, 925⟩], 0x400000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1182, 0, []⟩, ⟨1182, #v[0, ((Nat.shiftLeft 1 6123)), ((Nat.shiftLeft 1 6123)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30740)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3975, 10, false, 2638⟩, ⟨(some 9), 32856, 6, false, 5490⟩], 0x4000000000000000000000000000100200000⟩, 0⟩,
  ⟨⟨1185, 0, []⟩, ⟨1185, #v[0, ((Nat.shiftLeft 1 21467)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3977, 15, true, 2074⟩], 0x4000⟩, 0⟩
]

private theorem mhnbReplayRows11_18_checked : mhnbReplayRows11_18.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_18_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_18 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
