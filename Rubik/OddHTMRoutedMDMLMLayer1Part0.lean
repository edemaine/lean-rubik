module

public import Rubik.OddHTMRoutedPhaseRawMixed
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows1_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[((Nat.shiftLeft 1 0)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 0, 0, false, 0⟩], 0x1⟩,
    0⟩,
  ⟨⟨20, 0, []⟩,
    ⟨20, rawLanesWithFallback 20 0 #v[0, ((Nat.shiftLeft 1 1)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 0, 0, false, 0⟩], 0x1000⟩,
    0⟩,
  ⟨⟨217, 0, []⟩,
    ⟨217, rawLanesWithFallback 217 0 #v[((Nat.shiftLeft 1 460)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 0, 0, false, 0⟩], 0x8⟩,
    0⟩,
  ⟨⟨672, 0, []⟩,
    ⟨672, rawLanesWithFallback 672 0 #v[((Nat.shiftLeft 1 124)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 0, 0, false, 0⟩], 0x10⟩,
    0⟩
]

theorem mdmlmPhaseRows1_0_checked : mdmlmPhaseRows1_0.all (fun row => row.check initialRawMixedLayer) = true := by
  decide +kernel

theorem mdmlmPhaseRows1_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows1_0 c).Sound 1 c :=
  savedRawMixedLayer_sound initialRawMixedLayer_sound mdmlmPhaseRows1_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
