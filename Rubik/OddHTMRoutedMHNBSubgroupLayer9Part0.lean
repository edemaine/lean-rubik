module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_0 : List RawMixedReplayRow := [
  ⟨⟨150, 0, []⟩, ⟨150, #v[((Nat.shiftLeft 1 4735)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 33, 0, false, 33⟩], 0x8⟩, 0⟩,
  ⟨⟨217, 0, []⟩, ⟨217, #v[((Nat.shiftLeft 1 35394)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12270)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 0, 0, false, 0⟩, ⟨(some 4), 672, 0, false, 672⟩], 0x1000000000000000000000000000000000000000000000008⟩, 0⟩,
  ⟨⟨288, 0, []⟩, ⟨288, #v[(decodePositions 4 0x88120bd14092900479), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 8 0xf1f011c401d0582f450546e08ccc092900479), 0, 0, 0, ((Nat.shiftLeft 1 10807)), 0, 0, 0], [⟨(some 0), 692, 0, true, 308⟩, ⟨(some 1), 16128, 5, true, 308⟩, ⟨(some 8), 4560, 10, false, 738⟩, ⟨(some 9), 30288, 2, false, 738⟩], 0x20000000060600000000000000000000000000000000000000000602⟩, 0⟩,
  ⟨⟨299, 0, []⟩, ⟨299, #v[0, ((Nat.shiftLeft 1 34277)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3985)), 0, ((Nat.shiftLeft 1 31032)), 0, 0, ((Nat.shiftLeft 1 10038)), 0, 0, ((Nat.shiftLeft 1 4951)), ((Nat.shiftLeft 1 22962)), 0, 0, ((Nat.shiftLeft 1 7504))], [⟨(some 3), 303, 11, false, 299⟩, ⟨(some 5), 22709, 0, true, 6987⟩, ⟨(some 7), 8309, 2, false, 6955⟩, ⟨(some 8), 4571, 10, true, 946⟩, ⟨(some 9), 30299, 2, true, 1138⟩], 0x20000002008000000001000000080000080000000000000000000000000200000⟩, 0⟩,
  ⟨⟨308, 0, []⟩, ⟨308, #v[0, 0, 0, ((Nat.shiftLeft 1 7627)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13251) ||| (Nat.shiftLeft 1 18725)), 0, 0, 0, ((Nat.shiftLeft 1 6766) ||| (Nat.shiftLeft 1 7627)), 0, 0, ((Nat.shiftLeft 1 1291)), 0, ((Nat.shiftLeft 1 30355)), 0, 0, 0, 0], [⟨(some 1), 16148, 0, false, 16148⟩, ⟨(some 8), 4580, 10, true, 1386⟩, ⟨(some 9), 30308, 2, true, 1386⟩], 0x4000000200000080000000001800000000000000000040000000000⟩, 0⟩,
  ⟨⟨471, 0, []⟩, ⟨471, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8760)), 0, 0, 0], [⟨(some 4), 439, 0, true, 343⟩], 0x200000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨738, 0, []⟩, ⟨738, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10170)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26480)), 0, 0, 0, 0], [⟨(some 3), 5010, 10, false, 1050⟩, ⟨(some 8), 1386, 0, false, 1386⟩], 0x4000000000000000000010000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨946, 0, []⟩, ⟨946, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28476)), 0, 0, 0], [⟨(some 8), 1138, 0, false, 1138⟩], 0x2000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows9_0_checked : mhnbReplayRows9_0.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_0_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_0 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
