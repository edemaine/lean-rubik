module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_49 : List RawMixedReplayRow := [
  ⟨⟨6045, 0, []⟩, ⟨6045, #v[0, 0, ((Nat.shiftLeft 1 5812)), 0, ((Nat.shiftLeft 1 13471)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8543)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10341, 11, false, 1509⟩, ⟨(some 8), 36338, 15, true, 9306⟩, ⟨(some 9), 7294, 13, false, 2357⟩], 0x8000000000000000040000080000000⟩, 0⟩,
  ⟨⟨6057, 0, []⟩, ⟨6057, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13595)), 0, 0, 0, 0], [⟨(some 0), 6444, 3, true, 2122⟩], 0x40000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6067, 0, []⟩, ⟨6067, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20754)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29731)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10391, 2, true, 1389⟩, ⟨(some 8), 36241, 1, true, 1374⟩], 0x20000000000000000000000040000000000000000000000⟩, 0⟩,
  ⟨⟨6075, 0, []⟩, ⟨6075, #v[0, 0, 0, ((Nat.shiftLeft 1 8730)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10407, 2, true, 1917⟩], 0x800000000⟩, 0⟩,
  ⟨⟨6076, 0, []⟩, ⟨6076, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20506)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10408, 2, true, 1821⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6083, 0, []⟩, ⟨6083, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30698)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34901)), 0, 0, 0, 0, 0], [⟨(some 0), 6423, 6, false, 6309⟩, ⟨(some 7), 26357, 8, false, 1917⟩], 0x80000000000000000000000800000000000000000000000000⟩, 0⟩,
  ⟨⟨6092, 0, []⟩, ⟨6092, #v[0, 0, 0, ((Nat.shiftLeft 1 25969)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20289))], [⟨(some 0), 6408, 5, true, 2227⟩, ⟨(some 3), 9602, 15, true, 1266⟩], 0x4000000000000000000000000000000000000000000000000000002000000000⟩, 0⟩,
  ⟨⟨6093, 0, []⟩, ⟨6093, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16329)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10414, 11, false, 2096⟩], 0x800000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_49_checked : mhnbReplayRows11_49.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_49_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_49 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_49_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
