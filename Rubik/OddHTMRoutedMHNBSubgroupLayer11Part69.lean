module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_69 : List RawMixedReplayRow := [
  ⟨⟨11684, 0, []⟩, ⟨11684, #v[0, ((Nat.shiftLeft 1 21529)), ((Nat.shiftLeft 1 21529)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19374)), 0, 0, 0, ((Nat.shiftLeft 1 19374)), 0, 0, ((Nat.shiftLeft 1 21529)), 0, 0, 0, 0, 0], [⟨(some 1), 5084, 13, true, 3020⟩, ⟨(some 9), 21743, 1, false, 5865⟩], 0x100000080000000000800000000000000000000000001002000⟩, 0⟩,
  ⟨⟨11685, 0, []⟩, ⟨11685, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12763) ||| (Nat.shiftLeft 1 27184)), 0, 0, ((Nat.shiftLeft 1 12763) ||| (Nat.shiftLeft 1 27184)), 0, 0, ((Nat.shiftLeft 1 35295)), 0, 0, ((Nat.shiftLeft 1 27184)), ((Nat.shiftLeft 1 38610)), 0, 0, 0, 0, ((Nat.shiftLeft 1 12763)), 0, ((Nat.shiftLeft 1 35295))], [⟨(some 2), 30988, 3, false, 13746⟩, ⟨(some 8), 13593, 15, true, 7913⟩, ⟨(some 9), 21742, 5, true, 1282⟩], 0x800001000000000000000880000000400000003000000010000000000000000000⟩, 0⟩,
  ⟨⟨11732, 0, []⟩, ⟨11732, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33661)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 31076, 6, true, 8946⟩], 0x80000000000000000000000⟩, 0⟩,
  ⟨⟨11828, 0, []⟩, ⟨11828, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3932)), ((Nat.shiftLeft 1 36715)), 0, ((Nat.shiftLeft 1 26131)), 0, 0, 0, ((Nat.shiftLeft 1 15637)), 0, ((Nat.shiftLeft 1 16411)), 0, ((Nat.shiftLeft 1 21243)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3932))], [⟨(some 0), 12192, 3, false, 400⟩, ⟨(some 1), 5349, 0, false, 5349⟩, ⟨(some 8), 13209, 1, true, 2073⟩, ⟨(some 9), 21671, 13, true, 2073⟩], 0x8000000000000000000080000100000004000000004000020000400000000000⟩, 0⟩,
  ⟨⟨11968, 0, []⟩, ⟨11968, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13305)), ((Nat.shiftLeft 1 16211)), ((Nat.shiftLeft 1 13305)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13305))], [⟨(some 1), 5483, 0, true, 5391⟩], 0x8000000000000000000000000000000008010020000000000000000000000000⟩, 0⟩,
  ⟨⟨12208, 0, []⟩, ⟨12208, #v[((Nat.shiftLeft 1 39635)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7592)), 0, ((Nat.shiftLeft 1 39635)), ((Nat.shiftLeft 1 7592)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39635)), 0, 0, ((Nat.shiftLeft 1 7592) ||| (Nat.shiftLeft 1 16388) ||| (Nat.shiftLeft 1 19424)), ((Nat.shiftLeft 1 39635)), 0, ((Nat.shiftLeft 1 16388)), 0], [⟨(some 0), 11815, 5, true, 5345⟩, ⟨(some 3), 38896, 1, false, 400⟩, ⟨(some 6), 12192, 3, false, 400⟩], 0x200000020200000000200000000000000000000800040000800000000000002⟩, 0⟩,
  ⟨⟨12209, 0, []⟩, ⟨12209, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27333)), 0, 0, 0], [⟨(some 4), 20012, 13, true, 6452⟩], 0x200000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨12316, 0, []⟩, ⟨12316, #v[(decodePositions 5 0x71a80bff207e800b9300c35), ((Nat.shiftLeft 1 25225) ||| (Nat.shiftLeft 1 30357)), 0, (decodePositions 4 0xc32207da4004380083), ((Nat.shiftLeft 1 30357)), (decodePositions 4 0x3ed205660004380083), ((Nat.shiftLeft 1 25225) ||| (Nat.shiftLeft 1 30357)), (decodePositions 6 0x38d406deb0b46c120d00fd001726), ((Nat.shiftLeft 1 135) ||| (Nat.shiftLeft 1 4245) ||| (Nat.shiftLeft 1 8041)), ((Nat.shiftLeft 1 21848) ||| (Nat.shiftLeft 1 23730) ||| (Nat.shiftLeft 1 37579)), (decodePositions 5 0x6deb03f4005c9809dd80087), (decodePositions 5 0x794e0ed2a18a242e5905558), ((Nat.shiftLeft 1 25225) ||| (Nat.shiftLeft 1 30357)), ((Nat.shiftLeft 1 135) ||| (Nat.shiftLeft 1 5051)), (decodePositions 6 0x4a3b08d240288204254004380083), (decodePositions 7 0x1e5383b4a862890b964155602020007f0), (decodePositions 6 0x4d1c871a80b46c07e800b93012c8), (decodePositions 4 0x126d8172c82aac04f4a), (decodePositions 4 0x126d818a242e59030e3), ((Nat.shiftLeft 1 28139)), ((Nat.shiftLeft 1 23094)), (decodePositions 5 0x936c0b9640c38c0e4e80397), ((Nat.shiftLeft 1 8096) ||| (Nat.shiftLeft 1 23094)), (decodePositions 5 0x92cb0b96413d28187181c9d)], [⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 3), 38044, 1, false, 2076⟩, ⟨(some 4), 17403, 9, true, 5854⟩, ⟨(some 5), 13276, 10, true, 5854⟩, ⟨(some 6), 10516, 2, false, 2076⟩, ⟨(some 7), 10882, 0, true, 5854⟩, ⟨(some 8), 12335, 6, false, 7408⟩, ⟨(some 9), 21400, 7, false, 7408⟩], 0x6400222002004008224160c91d2030300e00722102280f080094200c1000100128⟩, 0⟩
]

private theorem mhnbReplayRows11_69_checked : mhnbReplayRows11_69.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_69_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_69 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_69_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
