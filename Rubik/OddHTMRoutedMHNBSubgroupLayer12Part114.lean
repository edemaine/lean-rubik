module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_114 : List RawMixedReplayRow := [
  ⟨⟨6799, 0, []⟩, ⟨6799, #v[0, (decodePositions 4 0x12466182cc2f43057f2), ((Nat.shiftLeft 1 25314) ||| (Nat.shiftLeft 1 37427)), 0, ((Nat.shiftLeft 1 24198) ||| (Nat.shiftLeft 1 31765) ||| (Nat.shiftLeft 1 34523)), 0, ((Nat.shiftLeft 1 18265) ||| (Nat.shiftLeft 1 24198) ||| (Nat.shiftLeft 1 24755)), 0, 0, ((Nat.shiftLeft 1 18265) ||| (Nat.shiftLeft 1 31765)), ((Nat.shiftLeft 1 20589)), ((Nat.shiftLeft 1 8530) ||| (Nat.shiftLeft 1 18265) ||| (Nat.shiftLeft 1 24755)), ((Nat.shiftLeft 1 34672)), ((Nat.shiftLeft 1 17206)), 0, (decodePositions 4 0x10ee0182cc2f4304759), 0, ((Nat.shiftLeft 1 34077)), (decodePositions 4 0x105041e0241b07811c6), 0, 0, ((Nat.shiftLeft 1 34835)), 0, ((Nat.shiftLeft 1 24755) ||| (Nat.shiftLeft 1 29137) ||| (Nat.shiftLeft 1 31448))], [⟨(some 0), 7144, 0, false, 7144⟩, ⟨(some 2), 6105, 0, false, 6105⟩, ⟨(some 3), 8891, 15, true, 2025⟩, ⟨(some 4), 9630, 14, false, 1316⟩, ⟨(some 5), 1885, 0, false, 1885⟩, ⟨(some 6), 21795, 10, false, 5391⟩, ⟨(some 7), 27073, 4, true, 2067⟩, ⟨(some 8), 38486, 12, true, 9043⟩], 0x430000100000000c81000022000020008150020a00000002a0001600002200c000⟩, 0⟩,
  ⟨⟨6801, 0, []⟩, ⟨6801, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16528) ||| (Nat.shiftLeft 1 16856)), ((Nat.shiftLeft 1 39578)), ((Nat.shiftLeft 1 11904) ||| (Nat.shiftLeft 1 27358)), (decodePositions 6 0x43088704b0c77a17bb420ec04090), 0, 0, (decodePositions 4 0x10c221f8a838f304090), 0, ((Nat.shiftLeft 1 16528) ||| (Nat.shiftLeft 1 28747) ||| (Nat.shiftLeft 1 34321)), (decodePositions 5 0x63bd0b4d21389420ec00661), 0, ((Nat.shiftLeft 1 39578)), 0, 0, (decodePositions 7 0x23b604308871e60e09618ef420ec00fe7)], [⟨(some 0), 7140, 0, false, 7140⟩, ⟨(some 1), 11121, 11, false, 7151⟩, ⟨(some 8), 38489, 2, false, 7889⟩, ⟨(some 9), 6489, 13, false, 849⟩], 0xc040000020000180301000c0800000602004803000000000000000000000000000⟩, 0⟩,
  ⟨⟨6802, 0, []⟩, ⟨6802, #v[0, 0, 0, (decodePositions 4 0x10c60161381d4980a99), 0, ((Nat.shiftLeft 1 6164) ||| (Nat.shiftLeft 1 18481) ||| (Nat.shiftLeft 1 30160)), 0, 0, ((Nat.shiftLeft 1 11215) ||| (Nat.shiftLeft 1 17150)), ((Nat.shiftLeft 1 20664)), ((Nat.shiftLeft 1 14781) ||| (Nat.shiftLeft 1 21814) ||| (Nat.shiftLeft 1 22064)), 0, (decodePositions 4 0x123641dd603403850b8), ((Nat.shiftLeft 1 1236) ||| (Nat.shiftLeft 1 25785)), (decodePositions 6 0x2a9b051cf085fc0e6f41bec81c41), 0, ((Nat.shiftLeft 1 5546)), 0, 0, ((Nat.shiftLeft 1 14995) ||| (Nat.shiftLeft 1 22606)), 0, ((Nat.shiftLeft 1 19498) ||| (Nat.shiftLeft 1 23742)), ((Nat.shiftLeft 1 18481)), 0], [⟨(some 0), 7142, 0, false, 7142⟩, ⟨(some 1), 11122, 8, false, 7142⟩, ⟨(some 8), 38485, 2, true, 5445⟩, ⟨(some 9), 6490, 7, true, 304⟩], 0x80300000c0000040000181a02406001012000060000000100080c00000000⟩, 0⟩,
  ⟨⟨6812, 0, []⟩, ⟨6812, #v[0, ((Nat.shiftLeft 1 19743)), ((Nat.shiftLeft 1 30406)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6065)), ((Nat.shiftLeft 1 19743) ||| (Nat.shiftLeft 1 30406)), 0, 0, ((Nat.shiftLeft 1 18641) ||| (Nat.shiftLeft 1 19743)), 0, ((Nat.shiftLeft 1 18766) ||| (Nat.shiftLeft 1 19743) ||| (Nat.shiftLeft 1 30406)), ((Nat.shiftLeft 1 19743) ||| (Nat.shiftLeft 1 28025)), 0, 0, ((Nat.shiftLeft 1 4837)), 0, 0], [⟨(some 3), 8882, 6, true, 356⟩, ⟨(some 5), 1894, 0, false, 1894⟩, ⟨(some 6), 21811, 3, false, 1385⟩, ⟨(some 7), 27093, 12, false, 7173⟩, ⟨(some 8), 38482, 12, true, 7654⟩], 0x200000008408800018000000010020000000000000000000000004008000⟩, 0⟩,
  ⟨⟨6815, 0, []⟩, ⟨6815, #v[0, ((Nat.shiftLeft 1 6764) ||| (Nat.shiftLeft 1 15831)), ((Nat.shiftLeft 1 14036) ||| (Nat.shiftLeft 1 39504)), 0, 0, 0, ((Nat.shiftLeft 1 8636)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14383)), 0, 0, ((Nat.shiftLeft 1 1383) ||| (Nat.shiftLeft 1 7051) ||| (Nat.shiftLeft 1 11213)), 0, ((Nat.shiftLeft 1 39504)), 0, 0, 0, ((Nat.shiftLeft 1 7051) ||| (Nat.shiftLeft 1 28004)), 0, ((Nat.shiftLeft 1 7051) ||| (Nat.shiftLeft 1 33228))], [⟨(some 0), 7132, 5, true, 2219⟩, ⟨(some 1), 11135, 11, false, 7137⟩, ⟨(some 8), 38478, 12, true, 7650⟩, ⟨(some 9), 6503, 13, false, 863⟩], 0x4000030000000010000080400000002000000000000000100000000080803000⟩, 0⟩,
  ⟨⟨6818, 0, []⟩, ⟨6818, #v[0, ((Nat.shiftLeft 1 24621)), ((Nat.shiftLeft 1 6580)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 7122, 14, true, 1114⟩, ⟨(some 1), 11138, 6, true, 5357⟩], 0x1001000⟩, 0⟩,
  ⟨⟨6823, 0, []⟩, ⟨6823, #v[((Nat.shiftLeft 1 31944)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22922)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11288)), 0, 0, 0, 0, ((Nat.shiftLeft 1 27952)), ((Nat.shiftLeft 1 21073)), ((Nat.shiftLeft 1 1004)), 0, 0, 0, ((Nat.shiftLeft 1 18238) ||| (Nat.shiftLeft 1 30635)), 0], [⟨(some 1), 11143, 11, false, 7015⟩, ⟨(some 3), 8914, 8, false, 6823⟩, ⟨(some 8), 38455, 12, true, 6884⟩, ⟨(some 9), 6582, 7, true, 470⟩], 0x1010000000010020020000000000000020000000000000020000000000000400⟩, 0⟩,
  ⟨⟨6833, 0, []⟩, ⟨6833, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6593)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36969) ||| (Nat.shiftLeft 1 38964)), 0, 0, 0, 0, 0, 0], [⟨(some 1), 11153, 6, true, 6041⟩], 0x200000000000000000000000000000100000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_114_checked : mhnbReplayRows12_114.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_114_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_114 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_114_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
