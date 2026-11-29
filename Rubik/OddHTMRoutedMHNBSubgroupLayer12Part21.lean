module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_21 : List RawMixedReplayRow := [
  ⟨⟨849, 0, []⟩, ⟨849, #v[0, ((Nat.shiftLeft 1 38915)), 0, 0, ((Nat.shiftLeft 1 38915)), 0, ((Nat.shiftLeft 1 38915)), 0, 0, 0, 0, ((Nat.shiftLeft 1 38915)), 0, 0, 0, ((Nat.shiftLeft 1 20361) ||| (Nat.shiftLeft 1 20975)), 0, ((Nat.shiftLeft 1 38915)), ((Nat.shiftLeft 1 38915)), 0, 0, ((Nat.shiftLeft 1 38915)), 0, 0], [⟨(some 0), 852, 0, false, 852⟩, ⟨(some 4), 2050, 5, false, 868⟩], 0x10000000080100004400000000004000000000000080000200000001000⟩, 0⟩,
  ⟨⟨850, 0, []⟩, ⟨850, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32504)), 0, ((Nat.shiftLeft 1 2650)), ((Nat.shiftLeft 1 15203)), 0, 0, ((Nat.shiftLeft 1 38561)), ((Nat.shiftLeft 1 2650)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27624)), 0, 0, 0], [⟨(some 0), 854, 0, false, 854⟩, ⟨(some 1), 15250, 5, false, 854⟩], 0x20000000000000000002004000000020040000100000000000000000⟩, 0⟩,
  ⟨⟨851, 0, []⟩, ⟨851, #v[((Nat.shiftLeft 1 39198)), 0, 0, ((Nat.shiftLeft 1 39198)), 0, 0, 0, ((Nat.shiftLeft 1 39198)), ((Nat.shiftLeft 1 39198)), 0, ((Nat.shiftLeft 1 27427) ||| (Nat.shiftLeft 1 39198)), 0, 0, ((Nat.shiftLeft 1 39198)), 0, 0, ((Nat.shiftLeft 1 39198)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39198)), 0], [⟨(some 2), 3680, 6, true, 1284⟩, ⟨(some 5), 21029, 9, false, 5855⟩, ⟨(some 7), 5933, 4, true, 1269⟩], 0x20000000000000000800000004000000120000082000000000001000000008⟩, 0⟩,
  ⟨⟨852, 0, []⟩, ⟨852, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7652)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6535)), 0], [⟨(some 3), 4915, 12, false, 1435⟩, ⟨(some 9), 32556, 6, false, 1521⟩], 0x40000000000020000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨854, 0, []⟩, ⟨854, #v[0, 0, ((Nat.shiftLeft 1 6894)), 0, 0, 0, ((Nat.shiftLeft 1 6894)), 0, 0, ((Nat.shiftLeft 1 6894)), ((Nat.shiftLeft 1 9317)), ((Nat.shiftLeft 1 38533)), 0, 0, 0, ((Nat.shiftLeft 1 1054) ||| (Nat.shiftLeft 1 6894)), 0, 0, ((Nat.shiftLeft 1 38533)), ((Nat.shiftLeft 1 9317) ||| (Nat.shiftLeft 1 37144)), ((Nat.shiftLeft 1 9317)), ((Nat.shiftLeft 1 1054)), 0, 0], [⟨(some 3), 4919, 0, true, 2073⟩, ⟨(some 4), 2063, 10, false, 1384⟩, ⟨(some 5), 21036, 3, false, 1487⟩, ⟨(some 6), 26078, 9, true, 2073⟩, ⟨(some 7), 5940, 6, false, 1384⟩], 0x400202802000000006000000000100100100000001000000000008000000⟩, 0⟩,
  ⟨⟨855, 0, []⟩, ⟨855, #v[((Nat.shiftLeft 1 633)), 0, 0, 0, 0, ((Nat.shiftLeft 1 248) ||| (Nat.shiftLeft 1 26380)), 0, 0, 0, 0, ((Nat.shiftLeft 1 633)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 633)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 4918, 0, true, 1954⟩], 0x1000000000000000040000000000000800000000000010⟩, 0⟩,
  ⟨⟨856, 0, []⟩, ⟨856, #v[0, ((Nat.shiftLeft 1 22863) ||| (Nat.shiftLeft 1 29894)), ((Nat.shiftLeft 1 1238) ||| (Nat.shiftLeft 1 30008)), 0, ((Nat.shiftLeft 1 15435)), 0, ((Nat.shiftLeft 1 31346)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22863)), ((Nat.shiftLeft 1 4136) ||| (Nat.shiftLeft 1 29894)), 0, 0, ((Nat.shiftLeft 1 21632)), 0, (decodePositions 4 0xea701d3182ca7816a8), 0, 0, 0, ((Nat.shiftLeft 1 29894)), 0, ((Nat.shiftLeft 1 7542) ||| (Nat.shiftLeft 1 31346))], [⟨(some 0), 847, 0, false, 847⟩, ⟨(some 1), 15256, 11, false, 856⟩, ⟨(some 3), 4917, 0, true, 1841⟩, ⟨(some 6), 26080, 1, true, 6160⟩, ⟨(some 8), 1188, 0, false, 1188⟩, ⟨(some 9), 32560, 7, true, 5968⟩], 0x500000400000000004300010000000080020000000000000400001000101048000⟩, 0⟩,
  ⟨⟨857, 0, []⟩, ⟨857, #v[((Nat.shiftLeft 1 35123)), ((Nat.shiftLeft 1 28615) ||| (Nat.shiftLeft 1 39021)), ((Nat.shiftLeft 1 26232) ||| (Nat.shiftLeft 1 39021)), ((Nat.shiftLeft 1 35123)), ((Nat.shiftLeft 1 29438)), ((Nat.shiftLeft 1 36434)), (decodePositions 4 0x130da199e0110601ec8), ((Nat.shiftLeft 1 36434)), 0, ((Nat.shiftLeft 1 7484) ||| (Nat.shiftLeft 1 33055)), ((Nat.shiftLeft 1 35123) ||| (Nat.shiftLeft 1 36434)), (decodePositions 5 0x909e1206e1cbf8333c02b90), ((Nat.shiftLeft 1 26232)), ((Nat.shiftLeft 1 36434)), ((Nat.shiftLeft 1 35123) ||| (Nat.shiftLeft 1 36434)), (decodePositions 4 0x104c41e410397f06fc7), ((Nat.shiftLeft 1 36434)), ((Nat.shiftLeft 1 11152) ||| (Nat.shiftLeft 1 26232)), ((Nat.shiftLeft 1 26232) ||| (Nat.shiftLeft 1 28615)), ((Nat.shiftLeft 1 35123) ||| (Nat.shiftLeft 1 36434)), ((Nat.shiftLeft 1 36434)), ((Nat.shiftLeft 1 39021)), ((Nat.shiftLeft 1 36434)), ((Nat.shiftLeft 1 29438) ||| (Nat.shiftLeft 1 36497))], [⟨(some 0), 846, 9, true, 128⟩, ⟨(some 1), 15257, 11, false, 857⟩, ⟨(some 2), 3692, 13, false, 1484⟩, ⟨(some 7), 5944, 1, true, 5920⟩, ⟨(some 8), 1189, 0, false, 1189⟩, ⟨(some 9), 32561, 4, false, 6111⟩], 0x4080200210020081102008c0042004004c08422010002010180420020001102100⟩, 0⟩
]

private theorem mhnbReplayRows12_21_checked : mhnbReplayRows12_21.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_21_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_21 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_21_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
