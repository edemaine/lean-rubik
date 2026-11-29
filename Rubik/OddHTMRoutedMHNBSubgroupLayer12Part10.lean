module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_10 : List RawMixedReplayRow := [
  ⟨⟨291, 0, []⟩, ⟨291, #v[((Nat.shiftLeft 1 20831)), 0, 0, ((Nat.shiftLeft 1 20831)), 0, 0, 0, ((Nat.shiftLeft 1 20831)), 0, 0, ((Nat.shiftLeft 1 20831)), 0, 0, 0, ((Nat.shiftLeft 1 20831)), 0, 0, 0, ((Nat.shiftLeft 1 27820)), ((Nat.shiftLeft 1 20831)), ((Nat.shiftLeft 1 20831)), 0, ((Nat.shiftLeft 1 20831)), 0], [⟨(some 3), 307, 11, false, 291⟩, ⟨(some 6), 27651, 9, true, 6452⟩, ⟨(some 8), 4563, 10, false, 766⟩], 0x40000101008000000000004000000000040000001000000000002000000010⟩, 0⟩,
  ⟨⟨292, 0, []⟩, ⟨292, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2582)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4564, 10, true, 730⟩], 0x20000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨294, 0, []⟩, ⟨294, #v[0, ((Nat.shiftLeft 1 33257)), 0, 0, ((Nat.shiftLeft 1 26175)), 0, ((Nat.shiftLeft 1 39605)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32777) ||| (Nat.shiftLeft 1 33257)), 0, 0, ((Nat.shiftLeft 1 26175)), ((Nat.shiftLeft 1 33460)), 0, 0, 0, 0], [⟨(some 2), 291, 0, false, 291⟩, ⟨(some 4), 307, 11, false, 291⟩, ⟨(some 5), 22704, 5, false, 389⟩, ⟨(some 7), 8304, 9, false, 389⟩], 0x100800000020000000000000000000000001000002000000004000⟩, 0⟩,
  ⟨⟨295, 0, []⟩, ⟨295, #v[0, 0, 0, ((Nat.shiftLeft 1 22097)), 0, (decodePositions 4 0x13a081d3d437cc80c27), 0, ((Nat.shiftLeft 1 31648)), 0, ((Nat.shiftLeft 1 18471)), ((Nat.shiftLeft 1 2137) ||| (Nat.shiftLeft 1 5426) ||| (Nat.shiftLeft 1 22097)), 0, ((Nat.shiftLeft 1 18471)), ((Nat.shiftLeft 1 10612) ||| (Nat.shiftLeft 1 27336) ||| (Nat.shiftLeft 1 29941)), ((Nat.shiftLeft 1 5426)), 0, 0, ((Nat.shiftLeft 1 18471)), 0, ((Nat.shiftLeft 1 5426) ||| (Nat.shiftLeft 1 31564)), ((Nat.shiftLeft 1 40196)), ((Nat.shiftLeft 1 18471)), 0, ((Nat.shiftLeft 1 18471) ||| (Nat.shiftLeft 1 23074))], [⟨(some 0), 688, 0, true, 400⟩, ⟨(some 1), 16135, 5, true, 5349⟩, ⟨(some 3), 304, 0, false, 304⟩, ⟨(some 6), 27655, 5, false, 5445⟩, ⟨(some 8), 4567, 10, true, 1194⟩, ⟨(some 9), 30295, 2, true, 1194⟩], 0x1200000840000c0000800000000801080001008400004000030100080000000000⟩, 0⟩,
  ⟨⟨298, 0, []⟩, ⟨298, #v[((Nat.shiftLeft 1 5858)), 0, 0, 0, ((Nat.shiftLeft 1 9561)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4570, 15, true, 954⟩, ⟨(some 9), 30298, 7, false, 766⟩], 0x40000000000200⟩, 0⟩,
  ⟨⟨299, 0, []⟩, ⟨299, #v[((Nat.shiftLeft 1 22225)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22225)), 0, ((Nat.shiftLeft 1 12936)), 0, 0, 0, ((Nat.shiftLeft 1 22225) ||| (Nat.shiftLeft 1 39854)), 0, 0, ((Nat.shiftLeft 1 22225)), 0, 0, 0, ((Nat.shiftLeft 1 22225)), 0, 0, 0], [⟨(some 1), 16139, 10, true, 6117⟩, ⟨(some 8), 4571, 10, true, 946⟩, ⟨(some 9), 30299, 2, true, 1138⟩], 0x40000000020000000300000000000020000080000000000000000004⟩, 0⟩,
  ⟨⟨304, 0, []⟩, ⟨304, #v[((Nat.shiftLeft 1 31050) ||| (Nat.shiftLeft 1 36364)), 0, 0, ((Nat.shiftLeft 1 6403)), 0, ((Nat.shiftLeft 1 33186)), 0, ((Nat.shiftLeft 1 29374)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1778) ||| (Nat.shiftLeft 1 32791)), ((Nat.shiftLeft 1 12576) ||| (Nat.shiftLeft 1 37078)), 0, ((Nat.shiftLeft 1 27011) ||| (Nat.shiftLeft 1 31050)), 0, 0, ((Nat.shiftLeft 1 37078)), ((Nat.shiftLeft 1 17758) ||| (Nat.shiftLeft 1 30973)), 0, 0, 0], [⟨(some 0), 679, 0, true, 583⟩, ⟨(some 1), 16144, 5, true, 11828⟩, ⟨(some 8), 4576, 10, true, 850⟩, ⟨(some 9), 30304, 2, true, 850⟩], 0x2000080000060000081100000000000000000040010000000800000204⟩, 0⟩,
  ⟨⟨305, 0, []⟩, ⟨305, #v[((Nat.shiftLeft 1 2402)), 0, ((Nat.shiftLeft 1 3026)), ((Nat.shiftLeft 1 26441)), ((Nat.shiftLeft 1 3543)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15265)), 0, 0, 0, ((Nat.shiftLeft 1 35502)), ((Nat.shiftLeft 1 29538)), ((Nat.shiftLeft 1 22938)), ((Nat.shiftLeft 1 13062)), 0, 0, 0, 0, 0], [⟨(some 2), 307, 11, false, 291⟩, ⟨(some 3), 294, 0, false, 294⟩, ⟨(some 4), 291, 0, false, 291⟩, ⟨(some 5), 22720, 10, false, 6928⟩, ⟨(some 7), 8320, 2, false, 6928⟩, ⟨(some 8), 4577, 15, true, 898⟩], 0x4008004008000000000400000000000000000000801008000010⟩, 0⟩
]

private theorem mhnbReplayRows12_10_checked : mhnbReplayRows12_10.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_10_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_10 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
