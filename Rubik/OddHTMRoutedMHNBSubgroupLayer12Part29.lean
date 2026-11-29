module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_29 : List RawMixedReplayRow := [
  ⟨⟨976, 0, []⟩, ⟨976, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21873)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6886)), 0, 0, 0, 0], [⟨(some 4), 1779, 10, false, 759⟩, ⟨(some 5), 21256, 15, false, 987⟩], 0x400000000000000000000080000000000000000000000000000000⟩, 0⟩,
  ⟨⟨977, 0, []⟩, ⟨977, #v[((Nat.shiftLeft 1 28323)), ((Nat.shiftLeft 1 14426)), ((Nat.shiftLeft 1 14426)), ((Nat.shiftLeft 1 28323)), ((Nat.shiftLeft 1 14813)), 0, 0, ((Nat.shiftLeft 1 3070)), 0, ((Nat.shiftLeft 1 14979)), 0, 0, ((Nat.shiftLeft 1 14813)), ((Nat.shiftLeft 1 13808)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14813)), 0, ((Nat.shiftLeft 1 38525)), 0, 0, ((Nat.shiftLeft 1 38509))], [⟨(some 0), 1326, 1, true, 961⟩, ⟨(some 1), 15377, 11, false, 785⟩, ⟨(some 8), 1022, 6, false, 896⟩, ⟨(some 9), 32417, 13, false, 333⟩], 0x400000002000010000000000000200400000000010000080000040040100200200⟩, 0⟩,
  ⟨⟨980, 0, []⟩, ⟨980, #v[0, ((Nat.shiftLeft 1 3437)), 0, 0, 0, ((Nat.shiftLeft 1 13562)), ((Nat.shiftLeft 1 3437) ||| (Nat.shiftLeft 1 3542)), 0, 0, ((Nat.shiftLeft 1 9022) ||| (Nat.shiftLeft 1 14997)), 0, 0, ((Nat.shiftLeft 1 24217) ||| (Nat.shiftLeft 1 27247)), 0, ((Nat.shiftLeft 1 7766) ||| (Nat.shiftLeft 1 37133)), ((Nat.shiftLeft 1 3542) ||| (Nat.shiftLeft 1 17921)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26320)), ((Nat.shiftLeft 1 3542)), 0, 0], [⟨(some 3), 4634, 10, false, 788⟩, ⟨(some 4), 1790, 10, true, 1147⟩, ⟨(some 5), 21260, 1, true, 1124⟩, ⟨(some 6), 25940, 1, true, 788⟩, ⟨(some 9), 32420, 13, false, 332⟩], 0x10080000000000008400c000020000002100000001001000000000010000⟩, 0⟩,
  ⟨⟨981, 0, []⟩, ⟨981, #v[0, ((Nat.shiftLeft 1 1946) ||| (Nat.shiftLeft 1 3530)), ((Nat.shiftLeft 1 10641)), ((Nat.shiftLeft 1 2915)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10641)), 0, 0, ((Nat.shiftLeft 1 10623)), 0, 0, 0, ((Nat.shiftLeft 1 13849) ||| (Nat.shiftLeft 1 33689)), ((Nat.shiftLeft 1 38632)), 0, ((Nat.shiftLeft 1 259)), 0, 0, 0, ((Nat.shiftLeft 1 38632))], [⟨(some 0), 1321, 3, false, 162⟩, ⟨(some 1), 15381, 11, false, 789⟩, ⟨(some 8), 1011, 0, false, 1011⟩, ⟨(some 9), 32421, 13, false, 329⟩], 0x8000000000040000220000000000004000001000000000000000000401202000⟩, 0⟩,
  ⟨⟨987, 0, []⟩, ⟨987, #v[((Nat.shiftLeft 1 25132)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10502)), ((Nat.shiftLeft 1 380)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9449))], [⟨(some 1), 15387, 11, false, 907⟩, ⟨(some 8), 1064, 10, true, 1015⟩, ⟨(some 9), 32427, 7, true, 1408⟩], 0x800000000000000000000000000000000000000002000080000000000000000400⟩, 0⟩,
  ⟨⟨989, 0, []⟩, ⟨989, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3709)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31124)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1438, 0, false, 1438⟩], 0x400000000000000000000000080000000000000000⟩, 0⟩,
  ⟨⟨991, 0, []⟩, ⟨991, #v[0, 0, ((Nat.shiftLeft 1 18617)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15391, 11, false, 895⟩], 0x1000000⟩, 0⟩,
  ⟨⟨993, 0, []⟩, ⟨993, #v[((Nat.shiftLeft 1 1370)), 0, 0, ((Nat.shiftLeft 1 18387)), ((Nat.shiftLeft 1 23195)), 0, 0, 0, ((Nat.shiftLeft 1 1370)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23195)), ((Nat.shiftLeft 1 4364)), 0, 0, 0, ((Nat.shiftLeft 1 18387)), ((Nat.shiftLeft 1 23195) ||| (Nat.shiftLeft 1 31037)), 0, 0], [⟨(some 0), 1428, 0, false, 1428⟩, ⟨(some 1), 15393, 11, false, 911⟩], 0x30040000000000400800000000000000000020000000000400800000002⟩, 0⟩
]

private theorem mhnbReplayRows12_29_checked : mhnbReplayRows12_29.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_29_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_29 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_29_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
