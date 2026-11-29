module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_12 : List RawMixedReplayRow := [
  ⟨⟨326, 0, []⟩, ⟨326, #v[0, 0, 0, ((Nat.shiftLeft 1 33731)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31288) ||| (Nat.shiftLeft 1 33731)), ((Nat.shiftLeft 1 33299)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24628)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 658, 11, false, 326⟩, ⟨(some 4), 287, 11, false, 177⟩, ⟨(some 5), 22764, 6, false, 2635⟩], 0x1000000000000000000000010400000000000004000000000⟩, 0⟩,
  ⟨⟨327, 0, []⟩, ⟨327, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11413)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 659, 11, false, 327⟩], 0x200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨329, 0, []⟩, ⟨329, #v[0, 0, ((Nat.shiftLeft 1 26221)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11893)), 0, 0, ((Nat.shiftLeft 1 5602)), 0, 0, ((Nat.shiftLeft 1 7913) ||| (Nat.shiftLeft 1 17445)), 0, 0, 0, ((Nat.shiftLeft 1 26221)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 654, 11, false, 318⟩, ⟨(some 1), 16169, 10, true, 6093⟩, ⟨(some 3), 254, 15, false, 46⟩], 0x800000000003000000008000000080000000000004000000⟩, 0⟩,
  ⟨⟨330, 0, []⟩, ⟨330, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28947)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4652, 10, true, 1412⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨332, 0, []⟩, ⟨332, #v[0, ((Nat.shiftLeft 1 29426)), 0, 0, ((Nat.shiftLeft 1 4244) ||| (Nat.shiftLeft 1 29426) ||| (Nat.shiftLeft 1 34422)), 0, 0, ((Nat.shiftLeft 1 36356)), 0, ((Nat.shiftLeft 1 4244)), 0, 0, ((Nat.shiftLeft 1 4244) ||| (Nat.shiftLeft 1 29426)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4244) ||| (Nat.shiftLeft 1 34422)), ((Nat.shiftLeft 1 4244)), ((Nat.shiftLeft 1 37399)), 0, 0, 0, 0], [⟨(some 4), 281, 11, false, 185⟩, ⟨(some 5), 22773, 11, false, 8565⟩, ⟨(some 9), 30332, 13, false, 980⟩], 0x801021000000000000020000000200000400000042000000020000⟩, 0⟩,
  ⟨⟨333, 0, []⟩, ⟨333, #v[((Nat.shiftLeft 1 9567)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20436) ||| (Nat.shiftLeft 1 39356)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39356)), 0, 0, ((Nat.shiftLeft 1 20436) ||| (Nat.shiftLeft 1 39356)), 0, 0, ((Nat.shiftLeft 1 2965)), 0, ((Nat.shiftLeft 1 20436))], [⟨(some 1), 16173, 6, false, 12897⟩, ⟨(some 2), 358, 0, false, 358⟩, ⟨(some 5), 22772, 7, true, 7772⟩, ⟨(some 6), 27693, 7, true, 7653⟩, ⟨(some 7), 8372, 2, false, 6427⟩], 0x80000400000000300000000800000000000000820000000000000000000000008⟩, 0⟩,
  ⟨⟨334, 0, []⟩, ⟨334, #v[0, (decodePositions 5 0x83630b05006c080c1d8123a), 0, 0, 0, 0, ((Nat.shiftLeft 1 6914)), 0, 0, ((Nat.shiftLeft 1 28643) ||| (Nat.shiftLeft 1 33635)), 0, (decodePositions 4 0x106c61fcbc366b05828), ((Nat.shiftLeft 1 6914) ||| (Nat.shiftLeft 1 33635)), 0, 0, ((Nat.shiftLeft 1 6914)), 0, ((Nat.shiftLeft 1 22568) ||| (Nat.shiftLeft 1 32559) ||| (Nat.shiftLeft 1 33635)), ((Nat.shiftLeft 1 30915)), 0, 0, ((Nat.shiftLeft 1 17271) ||| (Nat.shiftLeft 1 25802)), 0, ((Nat.shiftLeft 1 15557))], [⟨(some 0), 653, 11, false, 325⟩, ⟨(some 1), 16174, 2, true, 6788⟩], 0x4000030000000080100000400000002004000010000000080000000000001000⟩, 0⟩,
  ⟨⟨338, 0, []⟩, ⟨338, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17559)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19478)), 0, ((Nat.shiftLeft 1 17559)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 642, 12, false, 162⟩], 0x200000800000000000000000000000100000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_12_checked : mhnbReplayRows12_12.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_12_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_12 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
