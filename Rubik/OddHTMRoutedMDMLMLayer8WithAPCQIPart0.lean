module

public import Rubik.OddHTMRoutedMDMLMLayer7Complete
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows8_0 : List RawMixedReplayRow := [
  ⟨⟨17882, 0, []⟩,
    ⟨17882, rawLanesWithFallback 17882 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10822)), 0, 0, 0, ((Nat.shiftLeft 1 10822)), 0, 0, 0], [⟨(some 1), 2780, 10, false, 1386⟩], 0x40000000000400000000000000000000000000000000000000000000⟩,
    0⟩
]

private theorem apcqiReplayRows8_0_checked : apcqiReplayRows8_0.all (fun row => row.checkFused mdmlmPhaseLayer7Complete) = true := by
  decide +kernel

theorem apcqiReplayRows8_0_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows8_0 c).Sound 8 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer7Complete_sound apcqiReplayRows8_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
