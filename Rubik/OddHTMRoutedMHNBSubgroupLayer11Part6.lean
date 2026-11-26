module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_6 : List RawMixedReplayRow := [
  ⟨⟨304, 0, []⟩, ⟨304, #v[((Nat.shiftLeft 1 302) ||| (Nat.shiftLeft 1 398)), 0, 0, 0, ((Nat.shiftLeft 1 515)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14273)), 0, 0, 0, 0, ((Nat.shiftLeft 1 398)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 679, 0, true, 583⟩, ⟨(some 3), 295, 0, false, 295⟩], 0x1000000000000004000000000000000000200000000010⟩, 0⟩,
  ⟨⟨308, 0, []⟩, ⟨308, #v[((Nat.shiftLeft 1 14928) ||| (Nat.shiftLeft 1 37755)), ((Nat.shiftLeft 1 38232)), 0, 0, ((Nat.shiftLeft 1 18836)), 0, ((Nat.shiftLeft 1 9237) ||| (Nat.shiftLeft 1 22705) ||| (Nat.shiftLeft 1 30589)), ((Nat.shiftLeft 1 14928) ||| (Nat.shiftLeft 1 37755)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4726) ||| (Nat.shiftLeft 1 13105)), 0, 0, ((Nat.shiftLeft 1 9237) ||| (Nat.shiftLeft 1 22705)), 0, ((Nat.shiftLeft 1 18836))], [⟨(some 0), 672, 0, false, 672⟩, ⟨(some 1), 16148, 0, false, 16148⟩, ⟨(some 3), 288, 0, false, 288⟩, ⟨(some 4), 303, 11, false, 299⟩, ⟨(some 5), 22725, 0, true, 7169⟩, ⟨(some 6), 27668, 1, false, 16532⟩, ⟨(some 9), 30308, 2, true, 1386⟩], 0x40000400000000180000000000000000000000000000810400004000000001020⟩, 0⟩,
  ⟨⟨325, 0, []⟩, ⟨325, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24766)), 0, 0, 0], [⟨(some 7), 8367, 11, true, 6927⟩], 0x1000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨329, 0, []⟩, ⟨329, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20325)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4642, 10, true, 1402⟩], 0x20000000000000⟩, 0⟩,
  ⟨⟨332, 0, []⟩, ⟨332, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16517) ||| (Nat.shiftLeft 1 26938)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 281, 11, false, 185⟩, ⟨(some 5), 22773, 11, false, 8565⟩], 0x30000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨333, 0, []⟩, ⟨333, #v[((Nat.shiftLeft 1 32199)), ((Nat.shiftLeft 1 5158)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11000)), 0, 0, 0, ((Nat.shiftLeft 1 8329)), 0, ((Nat.shiftLeft 1 11347)), ((Nat.shiftLeft 1 8329)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 16173, 6, false, 12897⟩, ⟨(some 2), 358, 0, false, 358⟩, ⟨(some 7), 8372, 2, false, 6427⟩, ⟨(some 9), 30333, 13, false, 977⟩], 0x880000004000000000800000000000000000000002008⟩, 0⟩,
  ⟨⟨335, 0, []⟩, ⟨335, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26924)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30335, 13, false, 983⟩], 0x10000000000000000000⟩, 0⟩,
  ⟨⟨343, 0, []⟩, ⟨343, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9947)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5531))], [⟨(some 1), 16183, 8, false, 8204⟩, ⟨(some 9), 30343, 7, true, 1182⟩], 0x800000000000000000000000000000000008000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_6_checked : mhnbReplayRows11_6.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_6_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_6 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
