module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_56 : List RawMixedReplayRow := [
  ⟨⟨1527, 0, []⟩, ⟨1527, #v[0, 0, (decodePositions 4 0xcf6a16778257f03af4), 0, 0, 0, ((Nat.shiftLeft 1 15092)), 0, 0, ((Nat.shiftLeft 1 15092) ||| (Nat.shiftLeft 1 23232)), 0, 0, ((Nat.shiftLeft 1 28341)), 0, 0, ((Nat.shiftLeft 1 16634) ||| (Nat.shiftLeft 1 19971) ||| (Nat.shiftLeft 1 23232)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1499, 0, false, 1499⟩, ⟨(some 1), 16767, 0, true, 6035⟩, ⟨(some 9), 32007, 5, false, 7125⟩], 0x80c00000400000002020000000100000000001800000⟩, 0⟩,
  ⟨⟨1532, 0, []⟩, ⟨1532, #v[0, 0, ((Nat.shiftLeft 1 146)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28646)), 0, ((Nat.shiftLeft 1 146) ||| (Nat.shiftLeft 1 28754)), ((Nat.shiftLeft 1 28646)), 0, 0, 0, ((Nat.shiftLeft 1 28646) ||| (Nat.shiftLeft 1 36550)), 0, 0, ((Nat.shiftLeft 1 146)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17033))], [⟨(some 0), 1488, 14, false, 3⟩, ⟨(some 2), 1316, 0, false, 1316⟩, ⟨(some 3), 4220, 10, false, 1374⟩, ⟨(some 4), 4457, 10, false, 1990⟩], 0x10000000000000000100000006000000000040110000200000000000000800000⟩, 0⟩,
  ⟨⟨1813, 0, []⟩, ⟨1813, #v[0, 0, ((Nat.shiftLeft 1 11056) ||| (Nat.shiftLeft 1 30778)), 0, 0, 0, ((Nat.shiftLeft 1 25635) ||| (Nat.shiftLeft 1 28207) ||| (Nat.shiftLeft 1 29844)), ((Nat.shiftLeft 1 15577) ||| (Nat.shiftLeft 1 35311)), 0, ((Nat.shiftLeft 1 29844)), 0, ((Nat.shiftLeft 1 4256) ||| (Nat.shiftLeft 1 29844) ||| (Nat.shiftLeft 1 38983)), ((Nat.shiftLeft 1 6705)), 0, ((Nat.shiftLeft 1 16840) ||| (Nat.shiftLeft 1 23019)), 0, ((Nat.shiftLeft 1 15502) ||| (Nat.shiftLeft 1 30959)), ((Nat.shiftLeft 1 15456)), 0, 0, 0, ((Nat.shiftLeft 1 38983) ||| (Nat.shiftLeft 1 39905)), 0, 0], [⟨(some 1), 16981, 5, false, 5879⟩, ⟨(some 2), 1148, 0, false, 1148⟩, ⟨(some 3), 4049, 0, true, 1965⟩, ⟨(some 4), 4786, 14, true, 981⟩, ⟨(some 5), 21759, 5, false, 6645⟩, ⟨(some 6), 27037, 9, true, 7120⟩, ⟨(some 7), 6783, 0, false, 6783⟩, ⟨(some 8), 3113, 10, false, 1953⟩], 0x5000000000002100000400000200a0000200004101000000000018000000⟩, 0⟩,
  ⟨⟨1814, 0, []⟩, ⟨1814, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 4561)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4561)), 0, 0, 0, ((Nat.shiftLeft 1 27965)), 0, ((Nat.shiftLeft 1 4561) ||| (Nat.shiftLeft 1 5124))], [⟨(some 0), 1930, 0, false, 1930⟩, ⟨(some 1), 16982, 9, true, 1871⟩, ⟨(some 8), 3111, 10, false, 2001⟩], 0x404000020000000010000000000000000000000000000000000020000000000000⟩, 0⟩,
  ⟨⟨1816, 0, []⟩, ⟨1816, #v[0, ((Nat.shiftLeft 1 15123) ||| (Nat.shiftLeft 1 26012) ||| (Nat.shiftLeft 1 34669)), 0, 0, ((Nat.shiftLeft 1 13269) ||| (Nat.shiftLeft 1 29753) ||| (Nat.shiftLeft 1 37955)), 0, ((Nat.shiftLeft 1 13269)), 0, 0, ((Nat.shiftLeft 1 13269) ||| (Nat.shiftLeft 1 28665)), 0, ((Nat.shiftLeft 1 8193) ||| (Nat.shiftLeft 1 8664) ||| (Nat.shiftLeft 1 26012)), ((Nat.shiftLeft 1 13269)), 0, ((Nat.shiftLeft 1 9219)), ((Nat.shiftLeft 1 13269)), 0, (decodePositions 4 0xeb421d64832ce015af), ((Nat.shiftLeft 1 9649) ||| (Nat.shiftLeft 1 38974)), 0, 0, ((Nat.shiftLeft 1 24165)), 0, 0], [⟨(some 0), 1927, 0, false, 1927⟩, ⟨(some 1), 16984, 11, false, 5920⟩, ⟨(some 2), 1147, 0, false, 1147⟩, ⟨(some 3), 4044, 6, false, 1836⟩, ⟨(some 4), 4784, 10, false, 1147⟩, ⟨(some 5), 21761, 10, false, 6785⟩, ⟨(some 6), 27040, 2, false, 11968⟩, ⟨(some 7), 6785, 0, false, 6785⟩, ⟨(some 8), 3108, 10, false, 1927⟩], 0x800000001104100040040000200064001200000008000021800000009000⟩, 0⟩,
  ⟨⟨1817, 0, []⟩, ⟨1817, #v[((Nat.shiftLeft 1 3781)), 0, 0, ((Nat.shiftLeft 1 32841)), 0, 0, ((Nat.shiftLeft 1 35459)), 0, 0, 0, ((Nat.shiftLeft 1 9169)), ((Nat.shiftLeft 1 22403)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1926, 0, false, 1926⟩, ⟨(some 8), 3109, 10, false, 1999⟩], 0x400800000000000080000040000000200⟩, 0⟩,
  ⟨⟨1821, 0, []⟩, ⟨1821, #v[0, ((Nat.shiftLeft 1 17762)), 0, 0, ((Nat.shiftLeft 1 3515)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4368)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1921, 8, false, 196⟩, ⟨(some 1), 16989, 11, false, 5925⟩, ⟨(some 9), 32060, 7, true, 6420⟩], 0x800000000000000000000200000002000⟩, 0⟩,
  ⟨⟨1823, 0, []⟩, ⟨1823, #v[0, ((Nat.shiftLeft 1 30882)), ((Nat.shiftLeft 1 2676) ||| (Nat.shiftLeft 1 2903) ||| (Nat.shiftLeft 1 12643)), 0, (decodePositions 4 0xdcd00f7a018b180419), 0, (decodePositions 7 0x23670373404cb0094420d3a012a102188), 0, 0, (decodePositions 6 0x46ce086f60dcd0132c025ad834e8), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15909) ||| (Nat.shiftLeft 1 36252)), 0, ((Nat.shiftLeft 1 3704) ||| (Nat.shiftLeft 1 12643)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4103)), 0], [⟨(some 0), 1924, 4, false, 136⟩, ⟨(some 1), 16991, 3, false, 5913⟩, ⟨(some 8), 3103, 10, false, 2719⟩, ⟨(some 9), 32059, 15, false, 13709⟩], 0x8000000000010100000400000000000003030000018180040600000801000⟩, 0⟩
]

private theorem mhnbReplayRows12_56_checked : mhnbReplayRows12_56.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_56_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_56 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_56_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
