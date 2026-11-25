module

public import Rubik.OddHTMRoutedMDMLMLayer6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseCompleteSupplement7_0 : List RawMixedReplayRow := [
  ⟨⟨3978, 0, []⟩, ⟨3978, #v[0, 0, ((Nat.shiftLeft 1 18497)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 19100, 12, false, 8929⟩], 0x1000000⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36550)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 5441, 0, false, 5441⟩], 0x80000000000000⟩, 0⟩,
  ⟨⟨6611, 0, []⟩, ⟨6611, #v[0, 0, 0, ((Nat.shiftLeft 1 34867)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34867)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10931, 8, false, 6615⟩], 0x1000000000000000000000000000000800000000⟩, 0⟩,
  ⟨⟨17612, 0, []⟩, ⟨17612, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5177)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 20088, 5, false, 2252⟩], 0x2000000000000000000000000000000000⟩, 0⟩
]

theorem mdmlmPhaseCompleteSupplement7_0_checked : mdmlmPhaseCompleteSupplement7_0.all (fun row => row.check mdmlmPhaseLayer6) = true := by
  decide +kernel

theorem mdmlmPhaseCompleteSupplement7_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseCompleteSupplement7_0 c).Sound 7 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer6_sound mdmlmPhaseCompleteSupplement7_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
