module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_63 : List RawMixedReplayRow := [
  ⟨⟨7654, 0, []⟩, ⟨7654, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20269)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7623, 9, true, 6927⟩], 0x80000000000000000000000000000⟩, 0⟩,
  ⟨⟨7669, 0, []⟩, ⟨7669, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3825)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 6223, 0, false, 6223⟩], 0x40000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7675, 0, []⟩, ⟨7675, #v[0, 0, ((Nat.shiftLeft 1 37761)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25439)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25439)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6670)), 0, 0, 0, 0], [⟨(some 3), 7624, 15, true, 6989⟩, ⟨(some 5), 3355, 0, true, 1117⟩, ⟨(some 8), 37591, 13, false, 6919⟩], 0x200000000000000020000000000000000800000000000080000000⟩, 0⟩,
  ⟨⟨7679, 0, []⟩, ⟨7679, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37497)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 37595, 13, false, 6927⟩], 0x1000000000000000000000000000⟩, 0⟩,
  ⟨⟨7729, 0, []⟩, ⟨7729, #v[((Nat.shiftLeft 1 19353) ||| (Nat.shiftLeft 1 24273) ||| (Nat.shiftLeft 1 29640)), 0, ((Nat.shiftLeft 1 16089) ||| (Nat.shiftLeft 1 18336) ||| (Nat.shiftLeft 1 24326)), ((Nat.shiftLeft 1 1045) ||| (Nat.shiftLeft 1 17567)), ((Nat.shiftLeft 1 36411)), 0, 0, ((Nat.shiftLeft 1 31230)), 0, ((Nat.shiftLeft 1 25911) ||| (Nat.shiftLeft 1 36411)), ((Nat.shiftLeft 1 1045) ||| (Nat.shiftLeft 1 5878)), 0, ((Nat.shiftLeft 1 36411)), 0, ((Nat.shiftLeft 1 10664) ||| (Nat.shiftLeft 1 34169)), 0, ((Nat.shiftLeft 1 12813) ||| (Nat.shiftLeft 1 17217)), ((Nat.shiftLeft 1 16089)), 0, 0, ((Nat.shiftLeft 1 18058)), ((Nat.shiftLeft 1 29633) ||| (Nat.shiftLeft 1 32600)), 0, ((Nat.shiftLeft 1 35709) ||| (Nat.shiftLeft 1 36411) ||| (Nat.shiftLeft 1 39729))], [⟨(some 0), 9813, 10, true, 7169⟩, ⟨(some 1), 12777, 14, true, 7169⟩, ⟨(some 2), 7853, 10, true, 7659⟩, ⟨(some 3), 7370, 6, false, 1039⟩, ⟨(some 4), 7252, 7, true, 202⟩, ⟨(some 6), 20671, 2, false, 1039⟩, ⟨(some 7), 28591, 14, true, 7659⟩, ⟨(some 8), 37939, 1, true, 2638⟩, ⟨(some 9), 5821, 0, false, 5821⟩], 0x540003002000000020010000003000010001010080000100000008040980800026⟩, 0⟩,
  ⟨⟨7737, 0, []⟩, ⟨7737, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13562)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12783, 6, false, 5967⟩], 0x4000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7751, 0, []⟩, ⟨7751, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22044)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7263, 7, true, 2121⟩], 0x10000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7756, 0, []⟩, ⟨7756, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9585)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11313)), 0, 0, ((Nat.shiftLeft 1 40305)), 0], [⟨(some 7), 28642, 13, true, 7397⟩, ⟨(some 8), 38015, 12, false, 7427⟩], 0x800000002000000000000000000000000400000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_63_checked : mhnbReplayRows11_63.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_63_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_63 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_63_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
