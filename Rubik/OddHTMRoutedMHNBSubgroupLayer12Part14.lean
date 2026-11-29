module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_14 : List RawMixedReplayRow := [
  ⟨⟨389, 0, []⟩, ⟨389, #v[0, 0, 0, ((Nat.shiftLeft 1 29622)), ((Nat.shiftLeft 1 26012)), 0, ((Nat.shiftLeft 1 4488)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26012)), ((Nat.shiftLeft 1 9142)), ((Nat.shiftLeft 1 32158)), 0, ((Nat.shiftLeft 1 26012)), 0, ((Nat.shiftLeft 1 26012)), 0, 0, 0, ((Nat.shiftLeft 1 26012)), 0, 0], [⟨(some 0), 598, 11, true, 470⟩, ⟨(some 1), 16229, 5, true, 6884⟩], 0x10000000000100000400002002004000000000000080000200800000000⟩, 0⟩,
  ⟨⟨400, 0, []⟩, ⟨400, #v[0, ((Nat.shiftLeft 1 5194) ||| (Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 25382)), ((Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 25382)), ((Nat.shiftLeft 1 20810)), ((Nat.shiftLeft 1 22874)), 0, ((Nat.shiftLeft 1 22874) ||| (Nat.shiftLeft 1 25382)), 0, ((Nat.shiftLeft 1 19851)), ((Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 21360)), ((Nat.shiftLeft 1 30376)), 0, ((Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 25382)), ((Nat.shiftLeft 1 35610)), 0, 0, 0, (decodePositions 4 0xb2b414018263d820cf), (decodePositions 5 0x63260b2b414dc0280301809), 0, 0, ((Nat.shiftLeft 1 5194) ||| (Nat.shiftLeft 1 25382)), ((Nat.shiftLeft 1 30376)), ((Nat.shiftLeft 1 20486) ||| (Nat.shiftLeft 1 21360) ||| (Nat.shiftLeft 1 22874))], [⟨(some 0), 583, 0, false, 583⟩, ⟨(some 1), 16240, 3, false, 11828⟩, ⟨(some 8), 4481, 10, false, 1991⟩, ⟨(some 9), 30665, 2, false, 1991⟩], 0xc01003000000018030000000000001600001002000020008000020000980300000⟩, 0⟩,
  ⟨⟨401, 0, []⟩, ⟨401, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30809)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24787)), 0, 0], [⟨(some 4), 392, 0, true, 326⟩, ⟨(some 5), 22624, 6, false, 5867⟩], 0x200000000000000000000000000040000000000000000000000000000000⟩, 0⟩,
  ⟨⟨404, 0, []⟩, ⟨404, #v[0, ((Nat.shiftLeft 1 16143) ||| (Nat.shiftLeft 1 19680)), ((Nat.shiftLeft 1 36556)), 0, 0, 0, ((Nat.shiftLeft 1 16143) ||| (Nat.shiftLeft 1 19680)), 0, 0, ((Nat.shiftLeft 1 7833)), 0, 0, (decodePositions 4 0x12fe41ca941f87806ca), 0, 0, ((Nat.shiftLeft 1 29349) ||| (Nat.shiftLeft 1 36556)), 0, ((Nat.shiftLeft 1 683) ||| (Nat.shiftLeft 1 16143) ||| (Nat.shiftLeft 1 19680)), ((Nat.shiftLeft 1 7833)), 0, 0, ((Nat.shiftLeft 1 16143) ||| (Nat.shiftLeft 1 19680)), 0, ((Nat.shiftLeft 1 36556))], [⟨(some 3), 391, 0, true, 295⟩, ⟨(some 6), 27764, 6, false, 6802⟩], 0x100000080000000404000002000000010000000400000002000000000004008000⟩, 0⟩,
  ⟨⟨405, 0, []⟩, ⟨405, #v[0, 0, ((Nat.shiftLeft 1 16912) ||| (Nat.shiftLeft 1 22534)), 0, ((Nat.shiftLeft 1 8889) ||| (Nat.shiftLeft 1 10407)), 0, 0, ((Nat.shiftLeft 1 37998)), 0, ((Nat.shiftLeft 1 406) ||| (Nat.shiftLeft 1 38038) ||| (Nat.shiftLeft 1 39562)), 0, ((Nat.shiftLeft 1 25511)), ((Nat.shiftLeft 1 406)), 0, 0, 0, ((Nat.shiftLeft 1 29922)), ((Nat.shiftLeft 1 39562)), ((Nat.shiftLeft 1 22534)), 0, 0, 0, 0, 0], [⟨(some 0), 577, 2, false, 193⟩, ⟨(some 1), 16245, 3, false, 16149⟩, ⟨(some 2), 389, 0, false, 389⟩, ⟨(some 4), 397, 11, false, 389⟩, ⟨(some 5), 22628, 0, true, 6452⟩, ⟨(some 7), 8228, 11, true, 6452⟩, ⟨(some 8), 4484, 10, false, 2707⟩], 0x4000204000000000020004000220002000000020800008000000⟩, 0⟩,
  ⟨⟨432, 0, []⟩, ⟨432, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9349)), ((Nat.shiftLeft 1 9349)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4514, 4, false, 356⟩], 0x80100000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨433, 0, []⟩, ⟨433, #v[((Nat.shiftLeft 1 642)), 0, 0, ((Nat.shiftLeft 1 19693) ||| (Nat.shiftLeft 1 19763)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19763) ||| (Nat.shiftLeft 1 28362)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28362)), 0, 0, ((Nat.shiftLeft 1 19763)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 459, 4, true, 325⟩, ⟨(some 3), 365, 11, false, 37⟩, ⟨(some 4), 408, 5, true, 30⟩, ⟨(some 5), 22639, 0, true, 6223⟩, ⟨(some 7), 8239, 10, true, 6199⟩], 0x10000000010000000000000480000000000022000000008⟩, 0⟩,
  ⟨⟨436, 0, []⟩, ⟨436, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12225)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12225)), ((Nat.shiftLeft 1 12225)), 0, 0, 0], [⟨(some 6), 27796, 3, false, 12916⟩], 0x801000000000000000040000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_14_checked : mhnbReplayRows12_14.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_14_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_14 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_14_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
