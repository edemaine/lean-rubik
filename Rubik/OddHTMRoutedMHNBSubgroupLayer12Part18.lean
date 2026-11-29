module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_18 : List RawMixedReplayRow := [
  ⟨⟨758, 0, []⟩, ⟨758, #v[0, ((Nat.shiftLeft 1 3888) ||| (Nat.shiftLeft 1 25392)), 0, ((Nat.shiftLeft 1 12046)), ((Nat.shiftLeft 1 16079) ||| (Nat.shiftLeft 1 21218)), 0, ((Nat.shiftLeft 1 37434)), 0, 0, ((Nat.shiftLeft 1 37434)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37980)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37980))], [⟨(some 3), 4946, 0, true, 1346⟩, ⟨(some 4), 1589, 0, true, 987⟩, ⟨(some 5), 21180, 6, true, 759⟩], 0x40000000000000000000004000000000000000100000001000003008000008000⟩, 0⟩,
  ⟨⟨759, 0, []⟩, ⟨759, #v[((Nat.shiftLeft 1 10038)), ((Nat.shiftLeft 1 17280)), 0, ((Nat.shiftLeft 1 2236)), ((Nat.shiftLeft 1 17280)), 0, ((Nat.shiftLeft 1 17280)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13706) ||| (Nat.shiftLeft 1 17280) ||| (Nat.shiftLeft 1 37500)), ((Nat.shiftLeft 1 25672) ||| (Nat.shiftLeft 1 29538)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15946) ||| (Nat.shiftLeft 1 36824)), 0], [⟨(some 0), 827, 0, true, 783⟩, ⟨(some 1), 15159, 11, false, 1091⟩, ⟨(some 9), 32679, 4, false, 6309⟩], 0x8000000000000000480800000000000000000000000100000480000002002⟩, 0⟩,
  ⟨⟨760, 0, []⟩, ⟨760, #v[0, 0, ((Nat.shiftLeft 1 35060)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35060)), ((Nat.shiftLeft 1 3907)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35060)), ((Nat.shiftLeft 1 3907)), 0, 0, 0, 0, 0], [⟨(some 8), 1361, 0, false, 1361⟩, ⟨(some 9), 32680, 1, false, 6424⟩], 0x8020000000000000200800000000000000000000000100000000⟩, 0⟩,
  ⟨⟨761, 0, []⟩, ⟨761, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2461)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2461)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1586, 9, true, 758⟩], 0x8000000000000000200000000000000000000000⟩, 0⟩,
  ⟨⟨762, 0, []⟩, ⟨762, #v[((Nat.shiftLeft 1 6292)), ((Nat.shiftLeft 1 2216) ||| (Nat.shiftLeft 1 2860) ||| (Nat.shiftLeft 1 5080)), 0, ((Nat.shiftLeft 1 21783)), ((Nat.shiftLeft 1 5080) ||| (Nat.shiftLeft 1 30286)), 0, ((Nat.shiftLeft 1 2860) ||| (Nat.shiftLeft 1 5080) ||| (Nat.shiftLeft 1 16650)), 0, ((Nat.shiftLeft 1 6292)), 0, 0, ((Nat.shiftLeft 1 4593)), 0, 0, ((Nat.shiftLeft 1 6292)), ((Nat.shiftLeft 1 2148)), 0, 0, 0, ((Nat.shiftLeft 1 6292)), 0, 0, 0, ((Nat.shiftLeft 1 37516))], [⟨(some 0), 818, 4, false, 289⟩, ⟨(some 1), 15162, 7, false, 294⟩, ⟨(some 2), 4105, 0, true, 1345⟩, ⟨(some 9), 32682, 3, false, 1261⟩], 0x8000000000100000000000802000000004000000080010080040001000201008⟩, 0⟩,
  ⟨⟨763, 0, []⟩, ⟨763, #v[0, ((Nat.shiftLeft 1 10093)), ((Nat.shiftLeft 1 10093) ||| (Nat.shiftLeft 1 31691)), 0, 0, 0, ((Nat.shiftLeft 1 10093) ||| (Nat.shiftLeft 1 16080)), 0, 0, ((Nat.shiftLeft 1 8388) ||| (Nat.shiftLeft 1 19461) ||| (Nat.shiftLeft 1 22665)), 0, ((Nat.shiftLeft 1 10093)), ((Nat.shiftLeft 1 10093)), 0, 0, ((Nat.shiftLeft 1 1592) ||| (Nat.shiftLeft 1 10093) ||| (Nat.shiftLeft 1 24678)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 1597, 0, true, 1435⟩, ⟨(some 5), 21191, 5, true, 6309⟩, ⟨(some 6), 26203, 5, true, 6094⟩, ⟨(some 9), 32683, 3, false, 1161⟩], 0x84000000020040000500000010800000000018020000⟩, 0⟩,
  ⟨⟨764, 0, []⟩, ⟨764, #v[0, ((Nat.shiftLeft 1 4493)), ((Nat.shiftLeft 1 4280)), ((Nat.shiftLeft 1 27617) ||| (Nat.shiftLeft 1 38808)), 0, 0, 0, ((Nat.shiftLeft 1 30810) ||| (Nat.shiftLeft 1 32208)), 0, ((Nat.shiftLeft 1 7372) ||| (Nat.shiftLeft 1 39128)), ((Nat.shiftLeft 1 33068)), 0, 0, ((Nat.shiftLeft 1 5093)), ((Nat.shiftLeft 1 30417)), 0, 0, ((Nat.shiftLeft 1 4493)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4493))], [⟨(some 0), 816, 4, false, 49⟩, ⟨(some 1), 15164, 11, false, 1100⟩, ⟨(some 8), 1365, 0, false, 1365⟩], 0x40000000000000001000000010010000008000200000c0000000040800801000⟩, 0⟩,
  ⟨⟨765, 0, []⟩, ⟨765, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37432)), ((Nat.shiftLeft 1 4452) ||| (Nat.shiftLeft 1 32880)), 0, 0, 0, ((Nat.shiftLeft 1 14420) ||| (Nat.shiftLeft 1 37432)), 0, 0, ((Nat.shiftLeft 1 14285) ||| (Nat.shiftLeft 1 34788)), 0, 0, 0, ((Nat.shiftLeft 1 37432)), ((Nat.shiftLeft 1 32880)), ((Nat.shiftLeft 1 37334)), 0, ((Nat.shiftLeft 1 10724) ||| (Nat.shiftLeft 1 22547)), ((Nat.shiftLeft 1 37432))], [⟨(some 1), 15165, 13, true, 981⟩, ⟨(some 3), 4966, 10, false, 981⟩, ⟨(some 6), 26205, 2, true, 12897⟩, ⟨(some 8), 1364, 0, false, 1364⟩, ⟨(some 9), 32685, 1, false, 6425⟩], 0x101000000040080400000000080000000100000000008080400000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_18_checked : mhnbReplayRows12_18.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_18_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_18 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
