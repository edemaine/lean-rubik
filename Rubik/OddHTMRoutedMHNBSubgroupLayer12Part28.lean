module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_28 : List RawMixedReplayRow := [
  ⟨⟨956, 0, []⟩, ⟨956, #v[0, ((Nat.shiftLeft 1 22285)), ((Nat.shiftLeft 1 10274)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36015)), 0, 0, 0, ((Nat.shiftLeft 1 36210)), 0, 0, 0], [⟨(some 0), 864, 9, true, 32⟩, ⟨(some 9), 32618, 15, false, 7874⟩], 0x4000000000000200000000000000000000000000000000000000801000⟩, 0⟩,
  ⟨⟨958, 0, []⟩, ⟨958, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2755)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31236)), 0, 0, 0], [⟨(some 3), 4894, 0, true, 2362⟩, ⟨(some 7), 5986, 5, false, 921⟩], 0x100000000000000040000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨961, 0, []⟩, ⟨961, #v[0, 0, ((Nat.shiftLeft 1 21230)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24287)), 0, 0, ((Nat.shiftLeft 1 21230)), ((Nat.shiftLeft 1 21230)), 0, 0, 0, 0, 0], [⟨(some 8), 1027, 0, false, 1027⟩, ⟨(some 9), 32401, 13, false, 318⟩], 0x8010000000100000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨963, 0, []⟩, ⟨963, #v[((Nat.shiftLeft 1 15367)), 0, ((Nat.shiftLeft 1 11056) ||| (Nat.shiftLeft 1 34490)), ((Nat.shiftLeft 1 5838)), ((Nat.shiftLeft 1 38962)), ((Nat.shiftLeft 1 5838) ||| (Nat.shiftLeft 1 24969)), ((Nat.shiftLeft 1 19898) ||| (Nat.shiftLeft 1 34616)), ((Nat.shiftLeft 1 24969)), 0, ((Nat.shiftLeft 1 34490) ||| (Nat.shiftLeft 1 34616)), ((Nat.shiftLeft 1 7252) ||| (Nat.shiftLeft 1 15367)), ((Nat.shiftLeft 1 9285) ||| (Nat.shiftLeft 1 30125)), ((Nat.shiftLeft 1 11056)), 0, 0, ((Nat.shiftLeft 1 26133) ||| (Nat.shiftLeft 1 40307)), ((Nat.shiftLeft 1 10839)), ((Nat.shiftLeft 1 1195) ||| (Nat.shiftLeft 1 34616)), ((Nat.shiftLeft 1 40307)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3151))], [⟨(some 0), 1339, 0, false, 1339⟩, ⟨(some 1), 15363, 11, true, 781⟩, ⟨(some 2), 3880, 10, true, 1240⟩, ⟨(some 3), 4653, 10, true, 929⟩, ⟨(some 4), 1798, 10, true, 1091⟩, ⟨(some 5), 21243, 15, false, 1015⟩, ⟨(some 6), 25923, 1, true, 752⟩], 0x1000000000000020022080020000000201800c0110000801001001008008800008⟩, 0⟩,
  ⟨⟨965, 0, []⟩, ⟨965, #v[0, ((Nat.shiftLeft 1 17887)), ((Nat.shiftLeft 1 17887)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15033)), 0, ((Nat.shiftLeft 1 19713)), 0, 0, 0, ((Nat.shiftLeft 1 15033)), 0, ((Nat.shiftLeft 1 17887)), 0, 0, 0, ((Nat.shiftLeft 1 15033)), ((Nat.shiftLeft 1 36727)), ((Nat.shiftLeft 1 17887))], [⟨(some 0), 1342, 1, true, 1339⟩, ⟨(some 1), 15365, 11, false, 781⟩, ⟨(some 6), 25925, 1, true, 782⟩], 0x4200020000000000100000400000000008000010000000000000000000801000⟩, 0⟩,
  ⟨⟨970, 0, []⟩, ⟨970, #v[0, ((Nat.shiftLeft 1 11116)), 0, 0, ((Nat.shiftLeft 1 5712) ||| (Nat.shiftLeft 1 13874)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13874) ||| (Nat.shiftLeft 1 29843)), 0, 0, 0, 0, 0], [⟨(some 0), 1334, 1, true, 965⟩, ⟨(some 3), 4638, 10, true, 1170⟩, ⟨(some 4), 1784, 10, true, 907⟩, ⟨(some 6), 25930, 1, false, 811⟩], 0x880000000000000000000000000000000000001200000040000⟩, 0⟩,
  ⟨⟨971, 0, []⟩, ⟨971, #v[0, ((Nat.shiftLeft 1 23807)), 0, 0, 0, ((Nat.shiftLeft 1 14820)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33233)), 0, ((Nat.shiftLeft 1 14820) ||| (Nat.shiftLeft 1 34998) ||| (Nat.shiftLeft 1 39554)), 0, ((Nat.shiftLeft 1 17353)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11816)), ((Nat.shiftLeft 1 12843) ||| (Nat.shiftLeft 1 15589) ||| (Nat.shiftLeft 1 20173)), 0], [⟨(some 0), 1335, 1, true, 1091⟩, ⟨(some 1), 15371, 11, false, 783⟩, ⟨(some 8), 1015, 0, false, 1015⟩, ⟨(some 9), 32411, 13, false, 327⟩], 0x80a000000000000000040000203000800000000000000020000000000002000⟩, 0⟩,
  ⟨⟨975, 0, []⟩, ⟨975, #v[0, 0, ((Nat.shiftLeft 1 9099) ||| (Nat.shiftLeft 1 9109)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9790)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39150)), 0, 0, 0], [⟨(some 0), 1331, 1, true, 1215⟩, ⟨(some 1), 15375, 11, true, 759⟩, ⟨(some 8), 1024, 10, true, 987⟩], 0x2000000000000000000000000000001000000000000000000001800000⟩, 0⟩
]

private theorem mhnbReplayRows12_28_checked : mhnbReplayRows12_28.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_28_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_28 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_28_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
