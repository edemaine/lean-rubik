module

public import Rubik.OddHTMRoutedMDMLMLayer1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseRows2_0 : List RawMixedReplayRow := [
  ⟨⟨0, 0, []⟩,
    ⟨0, rawLanesWithFallback 0 0 #v[((Nat.shiftLeft 1 0)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 0, 0, false, 0⟩], 0x1⟩,
    0⟩,
  ⟨⟨165, 0, []⟩,
    ⟨165, rawLanesWithFallback 165 0 #v[0, ((Nat.shiftLeft 1 435)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 217, 0, false, 217⟩], 0x1000⟩,
    0⟩,
  ⟨⟨308, 0, []⟩,
    ⟨308, rawLanesWithFallback 308 0 #v[0, ((Nat.shiftLeft 1 123)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 672, 0, false, 672⟩], 0x1000⟩,
    0⟩,
  ⟨⟨2252, 0, []⟩,
    ⟨2252, rawLanesWithFallback 2252 0 #v[0, 0, 0, ((Nat.shiftLeft 1 1441)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4368, 4, false, 20⟩], 0x400000000⟩,
    0⟩,
  ⟨⟨8143, 0, []⟩,
    ⟨8143, rawLanesWithFallback 8143 0 #v[((Nat.shiftLeft 1 24232)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 7926, 9, false, 217⟩], 0x8⟩,
    0⟩,
  ⟨⟨15860, 0, []⟩,
    ⟨15860, rawLanesWithFallback 15860 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 15840, 3, false, 20⟩], 0x40000000000000000000⟩,
    0⟩,
  ⟨⟨28032, 0, []⟩,
    ⟨28032, rawLanesWithFallback 28032 0 #v[((Nat.shiftLeft 1 5176)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 27360, 1, false, 672⟩], 0x10⟩,
    0⟩
]

theorem mdmlmPhaseRows2_0_checked : mdmlmPhaseRows2_0.all (fun row => row.check mdmlmPhaseLayer1) = true := by
  decide +kernel

theorem mdmlmPhaseRows2_0_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseRows2_0 c).Sound 2 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer1_sound mdmlmPhaseRows2_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
