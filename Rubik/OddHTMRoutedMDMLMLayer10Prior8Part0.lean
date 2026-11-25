module

public import Rubik.OddHTMRoutedMDMLMLayer7Complete
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmForCoverRows8_0 : List RawMixedReplayRow := [
  ⟨⟨6615, 0, []⟩,
    ⟨6615, rawLanesWithFallback 6615 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33461)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10935, 3, false, 6611⟩], 0x400000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨7649, 0, []⟩,
    ⟨7649, rawLanesWithFallback 7649 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32813)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7666, 14, true, 1353⟩], 0x200000000000000000⟩,
    0⟩,
  ⟨⟨17882, 0, []⟩,
    ⟨17882, rawLanesWithFallback 17882 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 853)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 19698, 12, false, 1386⟩], 0x100000000000000⟩,
    0⟩
]

theorem mdmlmForCoverRows8_0_checked : mdmlmForCoverRows8_0.all (fun row => row.check mdmlmPhaseLayer7Complete) = true := by
  decide +kernel

theorem mdmlmForCoverRows8_0_sound : ∀ c, (savedRawMixedLayer mdmlmForCoverRows8_0 c).Sound 8 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer7Complete_sound mdmlmForCoverRows8_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
