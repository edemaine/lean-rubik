module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_14 : List RawMixedReplayRow := [
  ⟨⟨6346, 0, []⟩, ⟨6346, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5133)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7546, 14, false, 2039⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6389, 0, []⟩, ⟨6389, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18945)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 7007, 0, false, 7007⟩], 0x1000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6401, 0, []⟩, ⟨6401, #v[((Nat.shiftLeft 1 3094)), 0, 0, ((Nat.shiftLeft 1 233)), 0, 0, ((Nat.shiftLeft 1 23557)), ((Nat.shiftLeft 1 11387)), 0, ((Nat.shiftLeft 1 16279)), ((Nat.shiftLeft 1 233)), 0, (decodePositions 4 0xec6e15cd42a6580316), ((Nat.shiftLeft 1 1184) ||| (Nat.shiftLeft 1 36824)), 0, ((Nat.shiftLeft 1 8381)), ((Nat.shiftLeft 1 36824)), 0, ((Nat.shiftLeft 1 790)), 0, ((Nat.shiftLeft 1 23122)), ((Nat.shiftLeft 1 16279)), ((Nat.shiftLeft 1 233)), ((Nat.shiftLeft 1 25309))], [⟨(some 0), 6102, 14, false, 1303⟩, ⟨(some 1), 10718, 2, false, 1120⟩, ⟨(some 3), 9389, 7, true, 3507⟩, ⟨(some 4), 6998, 9, false, 1379⟩, ⟨(some 8), 36040, 8, false, 12866⟩, ⟨(some 9), 7898, 10, true, 7729⟩], 0x400041000020000100000280000001604000041000004010000000002000000020⟩, 0⟩,
  ⟨⟨6405, 0, []⟩, ⟨6405, #v[0, ((Nat.shiftLeft 1 22103) ||| (Nat.shiftLeft 1 24858)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15685)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35916)), 0, ((Nat.shiftLeft 1 22103) ||| (Nat.shiftLeft 1 37382)), ((Nat.shiftLeft 1 2099) ||| (Nat.shiftLeft 1 35899) ||| (Nat.shiftLeft 1 35916)), 0, ((Nat.shiftLeft 1 15685)), 0, 0, (decodePositions 4 0x103881fdc0284604325)], [⟨(some 0), 6097, 3, false, 3094⟩, ⟨(some 1), 10707, 11, false, 1891⟩, ⟨(some 2), 8800, 4, false, 8152⟩, ⟨(some 5), 1370, 4, true, 308⟩, ⟨(some 8), 36044, 4, false, 8929⟩, ⟨(some 9), 7911, 0, false, 7911⟩], 0xc04000000400008110400040000000000000000000000800000000000000104000⟩, 0⟩,
  ⟨⟨6611, 0, []⟩, ⟨6611, #v[0, 0, ((Nat.shiftLeft 1 21441)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19612)), 0, 0, 0, ((Nat.shiftLeft 1 19612)), 0, ((Nat.shiftLeft 1 19612)), 0, 0, 0, ((Nat.shiftLeft 1 19612) ||| (Nat.shiftLeft 1 21441)), 0, 0], [⟨(some 1), 10931, 8, false, 6615⟩, ⟨(some 9), 6994, 7, true, 5441⟩], 0x2000000000020000000800000000008000000000000000000000001000000⟩, 0⟩,
  ⟨⟨6615, 0, []⟩, ⟨6615, #v[0, 0, ((Nat.shiftLeft 1 10675) ||| (Nat.shiftLeft 1 16295) ||| (Nat.shiftLeft 1 16524)), 0, ((Nat.shiftLeft 1 11330) ||| (Nat.shiftLeft 1 13433)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14559)), 0, ((Nat.shiftLeft 1 35013)), ((Nat.shiftLeft 1 13433)), 0, 0, 0, (decodePositions 5 0x51a3086b40f1b01b680048c), 0, ((Nat.shiftLeft 1 16295)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14559))], [⟨(some 0), 6611, 0, false, 6611⟩, ⟨(some 1), 10935, 3, false, 6611⟩, ⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x800000000000000080060600000000004008002000000000000000600100800000⟩, 0⟩,
  ⟨⟨6797, 0, []⟩, ⟨6797, #v[0, ((Nat.shiftLeft 1 39890)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39890)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 38472, 12, false, 5490⟩], 0x40000000000000000000000000000000000000100000⟩, 0⟩,
  ⟨⟨6814, 0, []⟩, ⟨6814, #v[0, 0, 0, ((Nat.shiftLeft 1 24264)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27964)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 1891, 0, false, 1891⟩, ⟨(some 8), 38479, 6, false, 7628⟩], 0x20000000000000000000000000000000000008000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_14_checked : mhnbReplayRows10_14.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_14_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_14 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_14_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
