module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_8 : List RawMixedReplayRow := [
  ⟨⟨2026, 0, []⟩, ⟨2026, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4767)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 7056, 3, false, 470⟩], 0x800000000000000000000000000⟩, 0⟩,
  ⟨⟨2068, 0, []⟩, ⟨2068, #v[0, 0, 0, ((Nat.shiftLeft 1 2345)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2345)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3640, 7, false, 2248⟩, ⟨(some 6), 27244, 4, false, 2248⟩], 0x200000000000000000002000000000⟩, 0⟩,
  ⟨⟨2074, 0, []⟩, ⟨2074, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28526)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 4830, 10, false, 3020⟩], 0x20000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2076, 0, []⟩, ⟨2076, #v[((Nat.shiftLeft 1 25413)), 0, 0, ((Nat.shiftLeft 1 29292)), 0, ((Nat.shiftLeft 1 242) ||| (Nat.shiftLeft 1 11336)), 0, ((Nat.shiftLeft 1 11158) ||| (Nat.shiftLeft 1 14436) ||| (Nat.shiftLeft 1 20016)), 0, 0, ((Nat.shiftLeft 1 3128)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37584)), 0, 0, ((Nat.shiftLeft 1 39641)), 0, 0, ((Nat.shiftLeft 1 11336)), 0], [⟨(some 2), 883, 0, false, 883⟩, ⟨(some 4), 4837, 10, false, 883⟩, ⟨(some 5), 22260, 2, true, 5854⟩, ⟨(some 7), 7094, 8, true, 5854⟩], 0x400000000800000000800000000000000080000000c00009000008000000020⟩, 0⟩,
  ⟨⟨2096, 0, []⟩, ⟨2096, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36159)), 0, ((Nat.shiftLeft 1 36159)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 899, 0, false, 899⟩, ⟨(some 7), 7112, 8, false, 6082⟩], 0x800040000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2121, 0, []⟩, ⟨2121, #v[((Nat.shiftLeft 1 16647)), 0, 0, ((Nat.shiftLeft 1 28976)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29755)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 22287, 10, false, 7911⟩, ⟨(some 8), 3329, 0, true, 1245⟩, ⟨(some 9), 32360, 12, false, 7136⟩], 0x20000000000000000000000000000000000008000000400⟩, 0⟩,
  ⟨⟨2158, 0, []⟩, ⟨2158, #v[0, 0, ((Nat.shiftLeft 1 7287) ||| (Nat.shiftLeft 1 8783)), 0, 0, (decodePositions 5 0x9b6d12be21c184359c015b0), 0, 0, ((Nat.shiftLeft 1 38528)), 0, 0, 0, ((Nat.shiftLeft 1 7287)), ((Nat.shiftLeft 1 12567) ||| (Nat.shiftLeft 1 39789)), ((Nat.shiftLeft 1 1516)), ((Nat.shiftLeft 1 7287)), 0, 0, 0, ((Nat.shiftLeft 1 8880) ||| (Nat.shiftLeft 1 28769)), 0, 0, ((Nat.shiftLeft 1 8805) ||| (Nat.shiftLeft 1 28769)), 0], [⟨(some 0), 1709, 10, true, 1312⟩, ⟨(some 1), 17182, 14, true, 1312⟩, ⟨(some 2), 927, 0, false, 927⟩, ⟨(some 4), 4822, 15, true, 1422⟩, ⟨(some 5), 22296, 12, true, 1422⟩, ⟨(some 7), 7186, 5, false, 927⟩], 0x80000002400000000001002003100000000000020000003700000003000000⟩, 0⟩,
  ⟨⟨2232, 0, []⟩, ⟨2232, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34418)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17592, 6, false, 2252⟩], 0x800000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_8_checked : mhnbReplayRows10_8.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_8_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_8 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
