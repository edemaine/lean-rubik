module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_22 : List RawMixedReplayRow := [
  ⟨⟨1312, 0, []⟩, ⟨1312, #v[0, ((Nat.shiftLeft 1 12574)), ((Nat.shiftLeft 1 28512)), ((Nat.shiftLeft 1 39770)), 0, ((Nat.shiftLeft 1 3115) ||| (Nat.shiftLeft 1 3880)), 0, 0, 0, ((Nat.shiftLeft 1 28512)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21816) ||| (Nat.shiftLeft 1 23853)), 0, 0, ((Nat.shiftLeft 1 23853)), ((Nat.shiftLeft 1 3115)), 0, 0, 0, ((Nat.shiftLeft 1 20738))], [⟨(some 1), 15712, 11, false, 1312⟩, ⟨(some 2), 4216, 15, false, 1828⟩, ⟨(some 7), 6346, 0, false, 6346⟩, ⟨(some 9), 32980, 6, true, 5854⟩], 0x80000000020002000000a0000000000000000020000000000400001001002000⟩, 0⟩,
  ⟨⟨1316, 0, []⟩, ⟨1316, #v[((Nat.shiftLeft 1 25851)), 0, 0, ((Nat.shiftLeft 1 28298)), 0, ((Nat.shiftLeft 1 36671)), 0, 0, ((Nat.shiftLeft 1 14499)), ((Nat.shiftLeft 1 39504)), ((Nat.shiftLeft 1 10736)), ((Nat.shiftLeft 1 21023)), ((Nat.shiftLeft 1 5497)), ((Nat.shiftLeft 1 10736)), ((Nat.shiftLeft 1 20007)), 0, ((Nat.shiftLeft 1 10736) ||| (Nat.shiftLeft 1 27837)), 0, 0, ((Nat.shiftLeft 1 10736) ||| (Nat.shiftLeft 1 35551)), ((Nat.shiftLeft 1 10736) ||| (Nat.shiftLeft 1 35551) ||| (Nat.shiftLeft 1 36671)), 0, ((Nat.shiftLeft 1 29893)), ((Nat.shiftLeft 1 28093) ||| (Nat.shiftLeft 1 30626))], [⟨(some 0), 1104, 9, true, 386⟩, ⟨(some 2), 4220, 10, false, 1374⟩, ⟨(some 3), 4457, 10, false, 1990⟩, ⟨(some 6), 26519, 15, false, 6105⟩, ⟨(some 7), 6355, 3, true, 2025⟩, ⟨(some 8), 1282, 0, false, 1282⟩, ⟨(some 9), 32999, 15, false, 7913⟩], 0x5000000881100000041000100008100004041002000000000400002000000008⟩, 0⟩,
  ⟨⟨1340, 0, []⟩, ⟨1340, #v[0, 0, 0, ((Nat.shiftLeft 1 34432)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3737, 0, true, 2301⟩], 0x1000000000⟩, 0⟩,
  ⟨⟨1349, 0, []⟩, ⟨1349, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4576)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 1078, 10, true, 971⟩], 0x100000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1364, 0, []⟩, ⟨1364, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 17237)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11504) ||| (Nat.shiftLeft 1 14357) ||| (Nat.shiftLeft 1 35172)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4367, 0, true, 2217⟩], 0x2000000000000000000000000000001000000000000⟩, 0⟩,
  ⟨⟨1366, 0, []⟩, ⟨1366, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31178)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1948, 0, false, 1948⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨1374, 0, []⟩, ⟨1374, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29216)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29216)), 0, 0, ((Nat.shiftLeft 1 29216)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15774, 11, false, 1038⟩], 0x400000002000000000000040000000000000000000000⟩, 0⟩,
  ⟨⟨1375, 0, []⟩, ⟨1375, #v[0, 0, ((Nat.shiftLeft 1 38619)), 0, 0, 0, ((Nat.shiftLeft 1 38619)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26668)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 15775, 11, false, 1039⟩, ⟨(some 9), 33059, 10, false, 19361⟩], 0x20000000000000000000000000000000100000000001000000⟩, 0⟩
]

private theorem mhnbReplayRows11_22_checked : mhnbReplayRows11_22.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_22_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_22 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_22_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
