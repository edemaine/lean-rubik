module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_33 : List RawMixedReplayRow := [
  ⟨⟨1045, 0, []⟩, ⟨1045, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3547)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21594)), 0], [⟨(some 2), 3937, 10, true, 763⟩, ⟨(some 4), 1722, 5, true, 970⟩], 0x80000000000000000000000000000000000000080000000000000000000000⟩, 0⟩,
  ⟨⟨1049, 0, []⟩, ⟨1049, #v[0, 0, ((Nat.shiftLeft 1 26790)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26790)), ((Nat.shiftLeft 1 26790)), ((Nat.shiftLeft 1 21435)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25471)), ((Nat.shiftLeft 1 25983)), ((Nat.shiftLeft 1 26790))], [⟨(some 1), 15449, 11, false, 1385⟩, ⟨(some 2), 3941, 10, true, 767⟩, ⟨(some 7), 5848, 0, false, 5848⟩, ⟨(some 8), 1038, 0, false, 1038⟩], 0x200801000000000000000000000002008200000000000000000000000040000000⟩, 0⟩,
  ⟨⟨1050, 0, []⟩, ⟨1050, #v[0, ((Nat.shiftLeft 1 23273)), 0, 0, 0, 0, ((Nat.shiftLeft 1 20736)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20736)), 0, 0, 0, ((Nat.shiftLeft 1 23273)), 0, 0], [⟨(some 0), 1370, 4, true, 308⟩, ⟨(some 1), 15450, 2, true, 308⟩], 0x10000000000200000000000000000000000000000100000000000001000⟩, 0⟩,
  ⟨⟨1057, 0, []⟩, ⟨1057, #v[((Nat.shiftLeft 1 20493) ||| (Nat.shiftLeft 1 26488)), ((Nat.shiftLeft 1 19093)), ((Nat.shiftLeft 1 25067)), 0, 0, ((Nat.shiftLeft 1 13958)), ((Nat.shiftLeft 1 31194)), 0, 0, ((Nat.shiftLeft 1 19093) ||| (Nat.shiftLeft 1 26603)), 0, 0, ((Nat.shiftLeft 1 31194)), ((Nat.shiftLeft 1 38214)), 0, 0, 0, ((Nat.shiftLeft 1 38010)), ((Nat.shiftLeft 1 31194) ||| (Nat.shiftLeft 1 34219) ||| (Nat.shiftLeft 1 40313)), 0, ((Nat.shiftLeft 1 24397)), ((Nat.shiftLeft 1 13066)), 0, ((Nat.shiftLeft 1 11226))], [⟨(some 2), 3852, 6, false, 32⟩, ⟨(some 3), 4602, 12, false, 954⟩, ⟨(some 4), 1765, 10, true, 1411⟩, ⟨(some 5), 21337, 10, true, 5383⟩, ⟨(some 6), 26017, 8, true, 2378⟩, ⟨(some 7), 5863, 3, false, 5254⟩, ⟨(some 8), 1007, 0, false, 1007⟩], 0x40000801000004208000000000004008000000500000004010000000004020008⟩, 0⟩,
  ⟨⟨1061, 0, []⟩, ⟨1061, #v[0, ((Nat.shiftLeft 1 9051) ||| (Nat.shiftLeft 1 13034)), ((Nat.shiftLeft 1 24221) ||| (Nat.shiftLeft 1 36197)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8942)), 0, 0, ((Nat.shiftLeft 1 2709) ||| (Nat.shiftLeft 1 8942)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1366, 0, false, 1366⟩, ⟨(some 1), 15461, 11, false, 1261⟩, ⟨(some 2), 3854, 6, true, 326⟩, ⟨(some 4), 1769, 10, true, 1413⟩, ⟨(some 5), 21341, 10, true, 5399⟩, ⟨(some 8), 1003, 3, false, 931⟩], 0x5000000040000000000000000000000000008902000⟩, 0⟩,
  ⟨⟨1090, 0, []⟩, ⟨1090, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38886)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38886)), ((Nat.shiftLeft 1 38886)), 0, 0, ((Nat.shiftLeft 1 38886)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1214, 6, true, 320⟩], 0x400000002004000000000000000000200000000000⟩, 0⟩,
  ⟨⟨1091, 0, []⟩, ⟨1091, #v[0, ((Nat.shiftLeft 1 5450)), 0, 0, ((Nat.shiftLeft 1 15417)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36872)), ((Nat.shiftLeft 1 5450)), 0, 0, ((Nat.shiftLeft 1 5450)), 0, 0, ((Nat.shiftLeft 1 15417)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26317) ||| (Nat.shiftLeft 1 28388))], [⟨(some 2), 4020, 6, true, 1164⟩, ⟨(some 4), 1917, 0, false, 1917⟩, ⟨(some 7), 6011, 1, true, 903⟩, ⟨(some 8), 907, 0, false, 907⟩], 0x410000000000000200000020000000100010000000000000000002000000004000⟩, 0⟩,
  ⟨⟨1100, 0, []⟩, ⟨1100, #v[0, ((Nat.shiftLeft 1 1916) ||| (Nat.shiftLeft 1 7732) ||| (Nat.shiftLeft 1 31537)), ((Nat.shiftLeft 1 1916) ||| (Nat.shiftLeft 1 7732)), 0, ((Nat.shiftLeft 1 1916) ||| (Nat.shiftLeft 1 16506)), 0, ((Nat.shiftLeft 1 1286) ||| (Nat.shiftLeft 1 1916)), 0, ((Nat.shiftLeft 1 38985)), ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 24380)), 0, ((Nat.shiftLeft 1 24380)), 0, 0, 0, ((Nat.shiftLeft 1 1916) ||| (Nat.shiftLeft 1 31537)), ((Nat.shiftLeft 1 10619)), ((Nat.shiftLeft 1 1916)), 0, 0, 0, ((Nat.shiftLeft 1 1916) ||| (Nat.shiftLeft 1 24380)), 0, (decodePositions 4 0xbe781388403be00506)], [⟨(some 2), 4018, 0, true, 3766⟩, ⟨(some 4), 1909, 10, false, 1837⟩, ⟨(some 5), 20901, 1, true, 789⟩, ⟨(some 7), 6020, 1, true, 884⟩, ⟨(some 9), 32781, 1, true, 2613⟩], 0x850000900000000000404020000000000040002200080010200050000002084000⟩, 0⟩
]

private theorem mhnbReplayRows12_33_checked : mhnbReplayRows12_33.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_33_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_33 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_33_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
