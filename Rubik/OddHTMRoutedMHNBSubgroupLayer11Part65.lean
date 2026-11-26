module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_65 : List RawMixedReplayRow := [
  ⟨⟨7903, 0, []⟩, ⟨7903, #v[((Nat.shiftLeft 1 34388)), 0, 0, ((Nat.shiftLeft 1 34388)), 0, 0, 0, ((Nat.shiftLeft 1 34388)), 0, 0, ((Nat.shiftLeft 1 14547)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34388)), ((Nat.shiftLeft 1 27588)), 0, 0, ((Nat.shiftLeft 1 34388)), 0, 0, 0], [⟨(some 0), 9640, 11, true, 7912⟩, ⟨(some 3), 7302, 7, false, 583⟩, ⟨(some 4), 7687, 1, true, 2359⟩], 0x20000001000200000000000000040000000040000000002000000002⟩, 0⟩,
  ⟨⟨7912, 0, []⟩, ⟨7912, #v[((Nat.shiftLeft 1 12338)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12338) ||| (Nat.shiftLeft 1 19481)), ((Nat.shiftLeft 1 12338)), 0, ((Nat.shiftLeft 1 2776)), 0, 0, ((Nat.shiftLeft 1 3353)), 0, 0, ((Nat.shiftLeft 1 40024)), 0, 0, 0, ((Nat.shiftLeft 1 12338) ||| (Nat.shiftLeft 1 14869) ||| (Nat.shiftLeft 1 19268)), 0, ((Nat.shiftLeft 1 40024)), 0], [⟨(some 1), 12880, 4, false, 12208⟩, ⟨(some 3), 7317, 7, false, 1235⟩, ⟨(some 6), 20873, 2, false, 1235⟩], 0x10000940000000000400000008000000040000101080000000000000000010⟩, 0⟩,
  ⟨⟨7913, 0, []⟩, ⟨7913, #v[((Nat.shiftLeft 1 11970)), 0, ((Nat.shiftLeft 1 13526)), 0, ((Nat.shiftLeft 1 22442) ||| (Nat.shiftLeft 1 35946)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34173)), (decodePositions 4 0x118d42249022a182aae), 0, 0, ((Nat.shiftLeft 1 39461)), 0, ((Nat.shiftLeft 1 11970)), 0, 0, ((Nat.shiftLeft 1 17731))], [⟨(some 0), 9630, 14, false, 1316⟩, ⟨(some 2), 7412, 0, false, 7412⟩, ⟨(some 3), 7316, 13, false, 3092⟩, ⟨(some 4), 7697, 15, true, 1991⟩, ⟨(some 7), 28792, 1, false, 7408⟩, ⟨(some 9), 6407, 9, false, 6119⟩], 0x4000000100000080000081408000000000000000000000000010200002000010⟩, 0⟩,
  ⟨⟨8085, 0, []⟩, ⟨8085, #v[0, ((Nat.shiftLeft 1 16042)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30541)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23811)), 0], [⟨(some 2), 7948, 7, true, 389⟩, ⟨(some 8), 37106, 14, false, 9268⟩, ⟨(some 9), 8059, 1, true, 5254⟩], 0x20000000000000000000000200000000000000000000000000000000100000⟩, 0⟩,
  ⟨⟨8152, 0, []⟩, ⟨8152, #v[0, 0, ((Nat.shiftLeft 1 8330)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1211)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 37092, 1, false, 13708⟩], 0x40000000000000000000000000000000000080000000⟩, 0⟩,
  ⟨⟨8156, 0, []⟩, ⟨8156, #v[0, ((Nat.shiftLeft 1 34991)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20177)), ((Nat.shiftLeft 1 377) ||| (Nat.shiftLeft 1 8761) ||| (Nat.shiftLeft 1 20177)), 0, 0, 0, (decodePositions 4 0x1115e167642bfb05229), 0, 0, 0, 0, 0, (decodePositions 5 0x88af0d8840b12413b680f43), 0, 0, ((Nat.shiftLeft 1 34991)), 0, ((Nat.shiftLeft 1 19010) ||| (Nat.shiftLeft 1 34991))], [⟨(some 0), 8784, 6, true, 2996⟩, ⟨(some 1), 13065, 6, true, 7408⟩, ⟨(some 8), 37089, 1, false, 13727⟩, ⟨(some 9), 8136, 5, false, 2239⟩], 0x8000020000000180000000000000404000000002004000000000000000002000⟩, 0⟩,
  ⟨⟨8427, 0, []⟩, ⟨8427, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22428)), ((Nat.shiftLeft 1 22428)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8565, 0, false, 8565⟩, ⟨(some 7), 27897, 7, false, 8565⟩], 0x1000100000000000000000000⟩, 0⟩,
  ⟨⟨8560, 0, []⟩, ⟨8560, #v[0, ((Nat.shiftLeft 1 3283)), 0, ((Nat.shiftLeft 1 23944)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 8983, 6, true, 7796⟩, ⟨(some 5), 665, 11, false, 329⟩], 0x8000001000⟩, 0⟩
]

private theorem mhnbReplayRows11_65_checked : mhnbReplayRows11_65.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_65_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_65 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_65_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
