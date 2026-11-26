module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_42 : List RawMixedReplayRow := [
  ⟨⟨5265, 0, []⟩, ⟨5265, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32853)), 0, 0, ((Nat.shiftLeft 1 32853)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 5601, 0, true, 5231⟩], 0x2000000010000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5271, 0, []⟩, ⟨5271, #v[0, 0, ((Nat.shiftLeft 1 21074)), ((Nat.shiftLeft 1 25280)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9846)), 0, 0, 0, ((Nat.shiftLeft 1 7533)), ((Nat.shiftLeft 1 4730) ||| (Nat.shiftLeft 1 9438)), ((Nat.shiftLeft 1 9443)), 0, 0, 0], [⟨(some 3), 5607, 0, true, 5195⟩, ⟨(some 4), 5734, 0, true, 5362⟩, ⟨(some 5), 2389, 12, true, 955⟩, ⟨(some 8), 40070, 3, false, 7064⟩, ⟨(some 9), 8872, 15, false, 6869⟩], 0x208400400000000080000000000000000000000000000004010000000⟩, 0⟩,
  ⟨⟨5329, 0, []⟩, ⟨5329, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10418)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10418) ||| (Nat.shiftLeft 1 32882)), ((Nat.shiftLeft 1 10418)), 0, 0, 0, 0, ((Nat.shiftLeft 1 32882)), 0, 0, ((Nat.shiftLeft 1 4283) ||| (Nat.shiftLeft 1 32882)), 0], [⟨(some 3), 5349, 0, false, 5349⟩, ⟨(some 6), 23431, 5, false, 5349⟩], 0x200000000200000000000004008000000000000000000000800000000000000⟩, 0⟩,
  ⟨⟨5333, 0, []⟩, ⟨5333, #v[((Nat.shiftLeft 1 36043)), 0, 0, ((Nat.shiftLeft 1 15057) ||| (Nat.shiftLeft 1 24185) ||| (Nat.shiftLeft 1 36043)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36043) ||| (Nat.shiftLeft 1 39014)), ((Nat.shiftLeft 1 36043)), ((Nat.shiftLeft 1 9151)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2876)), 0, 0, ((Nat.shiftLeft 1 21489))], [⟨(some 2), 5340, 6, false, 824⟩, ⟨(some 7), 25595, 2, false, 1917⟩, ⟨(some 8), 39845, 15, false, 3452⟩, ⟨(some 9), 8693, 8, false, 2074⟩], 0x2000000000800000000000011003000000000000000000000000000c1000000400⟩, 0⟩,
  ⟨⟨5335, 0, []⟩, ⟨5335, #v[((Nat.shiftLeft 1 7826)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 5346, 5, true, 1009⟩], 0x20⟩, 0⟩,
  ⟨⟨5337, 0, []⟩, ⟨5337, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35549)), 0, 0], [⟨(some 8), 39849, 1, true, 2577⟩], 0x1000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5344, 0, []⟩, ⟨5344, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32585)), 0, 0, ((Nat.shiftLeft 1 38230)), 0, 0, 0, 0], [⟨(some 4), 5330, 9, true, 1009⟩], 0x400000002000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5345, 0, []⟩, ⟨5345, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21955)), 0, 0, ((Nat.shiftLeft 1 36208)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21955)), 0, 0, 0, ((Nat.shiftLeft 1 21955)), 0, 0, 0], [⟨(some 3), 5334, 5, true, 295⟩], 0x100000000001000000000000000040000000200000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_42_checked : mhnbReplayRows11_42.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_42_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_42 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_42_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
