module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_5 : List RawMixedReplayRow := [
  ⟨⟨126, 0, []⟩, ⟨126, #v[((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 29501) ||| (Nat.shiftLeft 1 31446)), ((Nat.shiftLeft 1 14280)), (decodePositions 4 0x11f6c21b703ee1837c8), ((Nat.shiftLeft 1 29501) ||| (Nat.shiftLeft 1 31446)), (decodePositions 6 0x47db07dc306f900b7dc0a8b01064), ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 29501)), ((Nat.shiftLeft 1 5398) ||| (Nat.shiftLeft 1 36790)), 0, ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 31446)), (decodePositions 4 0x11f6c21b701be401064), ((Nat.shiftLeft 1 31446)), ((Nat.shiftLeft 1 26664) ||| (Nat.shiftLeft 1 36790)), (decodePositions 4 0x11f6c21b701be401064), ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 29501) ||| (Nat.shiftLeft 1 31446)), ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 29501) ||| (Nat.shiftLeft 1 31446)), 0, 0, ((Nat.shiftLeft 1 36790)), ((Nat.shiftLeft 1 34524) ||| (Nat.shiftLeft 1 36790)), ((Nat.shiftLeft 1 29472)), ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 31446)), ((Nat.shiftLeft 1 14280)), ((Nat.shiftLeft 1 29472) ||| (Nat.shiftLeft 1 29501) ||| (Nat.shiftLeft 1 31446)), (decodePositions 4 0x11f6c21b701be401064)], [⟨(some 2), 79, 0, false, 79⟩, ⟨(some 3), 583, 0, false, 583⟩, ⟨(some 4), 607, 11, false, 79⟩, ⟨(some 5), 22440, 9, false, 79⟩, ⟨(some 6), 27486, 5, false, 583⟩, ⟨(some 7), 8040, 5, false, 79⟩, ⟨(some 8), 4734, 10, true, 3380⟩, ⟨(some 9), 30390, 2, true, 3380⟩], 0x20480080480100410000000048014010420080080480010402409004004008028⟩, 0⟩,
  ⟨⟨128, 0, []⟩, ⟨128, #v[0, ((Nat.shiftLeft 1 15510)), (decodePositions 4 0x103d21b0ac13a582534), 0, 0, 0, ((Nat.shiftLeft 1 15510) ||| (Nat.shiftLeft 1 27691) ||| (Nat.shiftLeft 1 32698)), 0, 0, ((Nat.shiftLeft 1 10473)), 0, ((Nat.shiftLeft 1 15510)), ((Nat.shiftLeft 1 15510)), 0, 0, ((Nat.shiftLeft 1 15510)), 0, 0, ((Nat.shiftLeft 1 15510)), 0, 0, ((Nat.shiftLeft 1 6771) ||| (Nat.shiftLeft 1 27691) ||| (Nat.shiftLeft 1 37624)), 0, ((Nat.shiftLeft 1 15510) ||| (Nat.shiftLeft 1 31935))], [⟨(some 0), 133, 11, true, 123⟩, ⟨(some 1), 15968, 9, true, 861⟩, ⟨(some 3), 587, 11, true, 323⟩, ⟨(some 6), 27488, 9, true, 1399⟩], 0x200000a0000000400000002000000010020000010000002400000000004008000⟩, 0⟩,
  ⟨⟨131, 0, []⟩, ⟨131, #v[0, 0, ((Nat.shiftLeft 1 16369)), ((Nat.shiftLeft 1 36108)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16369)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4084) ||| (Nat.shiftLeft 1 16369)), 0, 0, 0, 0, 0], [⟨(some 0), 135, 11, false, 131⟩, ⟨(some 5), 22445, 13, true, 5242⟩], 0x80000000000000002000000000000000000000008000800000⟩, 0⟩,
  ⟨⟨137, 0, []⟩, ⟨137, #v[0, ((Nat.shiftLeft 1 530) ||| (Nat.shiftLeft 1 21704) ||| (Nat.shiftLeft 1 31750)), 0, 0, 0, 0, (decodePositions 4 0x136f81f0182a6400212), 0, 0, ((Nat.shiftLeft 1 21704)), 0, ((Nat.shiftLeft 1 21682)), ((Nat.shiftLeft 1 530) ||| (Nat.shiftLeft 1 11133) ||| (Nat.shiftLeft 1 31750)), 0, 0, ((Nat.shiftLeft 1 5549) ||| (Nat.shiftLeft 1 20491)), 0, ((Nat.shiftLeft 1 530) ||| (Nat.shiftLeft 1 21704) ||| (Nat.shiftLeft 1 31750)), 0, 0, 0, ((Nat.shiftLeft 1 530) ||| (Nat.shiftLeft 1 21704) ||| (Nat.shiftLeft 1 31750)), 0, ((Nat.shiftLeft 1 39804))], [⟨(some 0), 126, 0, false, 126⟩, ⟨(some 1), 15977, 1, false, 11661⟩, ⟨(some 8), 4745, 10, false, 1895⟩, ⟨(some 9), 30401, 2, false, 1895⟩], 0x80030100000000301000c0000000602800002000000018180000000000300000⟩, 0⟩,
  ⟨⟨140, 0, []⟩, ⟨140, #v[0, ((Nat.shiftLeft 1 16811)), 0, 0, ((Nat.shiftLeft 1 16811)), ((Nat.shiftLeft 1 4223)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24081)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 89, 0, true, 45⟩, ⟨(some 4), 617, 11, true, 45⟩], 0x2000000000000000000000000000001000800000004000⟩, 0⟩,
  ⟨⟨145, 0, []⟩, ⟨145, #v[((Nat.shiftLeft 1 1856)), ((Nat.shiftLeft 1 36842)), 0, 0, ((Nat.shiftLeft 1 13976)), ((Nat.shiftLeft 1 7453)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7453)), ((Nat.shiftLeft 1 1856) ||| (Nat.shiftLeft 1 23268)), ((Nat.shiftLeft 1 3817)), ((Nat.shiftLeft 1 7816)), ((Nat.shiftLeft 1 13976)), 0, ((Nat.shiftLeft 1 17267)), 0, 0, 0, 0], [⟨(some 0), 237, 11, true, 185⟩, ⟨(some 1), 15985, 3, false, 2301⟩, ⟨(some 3), 522, 12, false, 145⟩, ⟨(some 4), 624, 2, false, 432⟩, ⟨(some 8), 4711, 10, false, 1124⟩, ⟨(some 9), 30361, 8, false, 145⟩], 0x8000001000440000801000000000000000000000102000000008002⟩, 0⟩,
  ⟨⟨146, 0, []⟩, ⟨146, #v[0, ((Nat.shiftLeft 1 1074)), 0, 0, ((Nat.shiftLeft 1 1074)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20058)), ((Nat.shiftLeft 1 30170)), 0, ((Nat.shiftLeft 1 21099)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21099)), ((Nat.shiftLeft 1 27329)), 0], [⟨(some 3), 527, 11, true, 335⟩, ⟨(some 4), 629, 0, true, 387⟩, ⟨(some 5), 22496, 9, true, 1067⟩, ⟨(some 6), 27506, 9, true, 1400⟩], 0x80200000000000000004000010020000000000000000000008000000008000⟩, 0⟩,
  ⟨⟨147, 0, []⟩, ⟨147, #v[0, 0, 0, ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 30996)), 0, ((Nat.shiftLeft 1 2405)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 30996)), 0, 0, ((Nat.shiftLeft 1 30996)), ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 8335)), 0, ((Nat.shiftLeft 1 2405)), 0, 0, 0, ((Nat.shiftLeft 1 2405) ||| (Nat.shiftLeft 1 8335)), 0, ((Nat.shiftLeft 1 30996)), 0], [⟨(some 2), 40, 0, false, 40⟩, ⟨(some 4), 628, 0, true, 388⟩, ⟨(some 5), 22497, 9, true, 6107⟩], 0x80000080000000000800002010000000120000000000000400005000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_5_checked : mhnbReplayRows12_5.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_5_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_5 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
