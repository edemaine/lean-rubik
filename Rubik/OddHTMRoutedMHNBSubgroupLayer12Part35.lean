module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_35 : List RawMixedReplayRow := [
  ⟨⟨1119, 0, []⟩, ⟨1119, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4896)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32821, 4, false, 6284⟩], 0x40000000000000⟩, 0⟩,
  ⟨⟨1120, 0, []⟩, ⟨1120, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35711)), 0, 0, ((Nat.shiftLeft 1 38927)), 0, 0], [⟨(some 0), 1303, 0, false, 1303⟩, ⟨(some 5), 20945, 10, false, 6797⟩], 0x10000001000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1121, 0, []⟩, ⟨1121, #v[0, ((Nat.shiftLeft 1 28607)), 0, 0, ((Nat.shiftLeft 1 15120) ||| (Nat.shiftLeft 1 28607)), 0, ((Nat.shiftLeft 1 13048)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26087) ||| (Nat.shiftLeft 1 36622)), 0, 0, ((Nat.shiftLeft 1 28607)), 0, ((Nat.shiftLeft 1 15120) ||| (Nat.shiftLeft 1 28607)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27162) ||| (Nat.shiftLeft 1 28607))], [⟨(some 0), 1302, 0, false, 1302⟩, ⟨(some 3), 4705, 0, true, 3985⟩, ⟨(some 6), 26344, 6, false, 6664⟩, ⟨(some 8), 879, 0, false, 879⟩, ⟨(some 9), 32824, 4, false, 6157⟩], 0x100000000000000004000002000000600000000000000000080001000000008000⟩, 0⟩,
  ⟨⟨1123, 0, []⟩, ⟨1123, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37498)), 0], [⟨(some 1), 15523, 11, false, 1107⟩], 0x10000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1124, 0, []⟩, ⟨1124, #v[((Nat.shiftLeft 1 24253)), ((Nat.shiftLeft 1 3870)), ((Nat.shiftLeft 1 17766)), ((Nat.shiftLeft 1 3470)), 0, ((Nat.shiftLeft 1 4495)), 0, ((Nat.shiftLeft 1 4495)), 0, ((Nat.shiftLeft 1 17766)), 0, 0, ((Nat.shiftLeft 1 15219)), 0, ((Nat.shiftLeft 1 6755)), 0, 0, ((Nat.shiftLeft 1 3870)), ((Nat.shiftLeft 1 3870)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20452))], [⟨(some 0), 1296, 10, false, 145⟩, ⟨(some 1), 15524, 11, false, 1124⟩, ⟨(some 3), 4711, 10, false, 1124⟩, ⟨(some 4), 1836, 0, false, 1836⟩, ⟨(some 5), 20949, 6, false, 6067⟩, ⟨(some 8), 867, 0, false, 867⟩], 0x80000000000000080100000080000010000000010000800002000004000801004⟩, 0⟩,
  ⟨⟨1125, 0, []⟩, ⟨1125, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16148)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16148)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 866, 9, true, 752⟩], 0x80000000000000000000000010000000000000000⟩, 0⟩,
  ⟨⟨1126, 0, []⟩, ⟨1126, #v[0, 0, 0, ((Nat.shiftLeft 1 23969)), ((Nat.shiftLeft 1 28784) ||| (Nat.shiftLeft 1 35058)), ((Nat.shiftLeft 1 3021)), 0, 0, ((Nat.shiftLeft 1 1670)), ((Nat.shiftLeft 1 28784)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1670) ||| (Nat.shiftLeft 1 32154)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3032)), 0], [⟨(some 0), 1301, 10, false, 177⟩, ⟨(some 1), 15526, 11, false, 1112⟩, ⟨(some 8), 864, 9, true, 32⟩, ⟨(some 9), 32826, 1, false, 9306⟩], 0x800000000000000000000081000000000001000040000010020280000000000⟩, 0⟩,
  ⟨⟨1135, 0, []⟩, ⟨1135, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2244)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2244)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1288, 0, false, 1288⟩], 0x200000000000000000000000000000100000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_35_checked : mhnbReplayRows12_35.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_35_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_35 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_35_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
