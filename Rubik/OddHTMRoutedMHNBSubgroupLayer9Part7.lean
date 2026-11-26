module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_7 : List RawMixedReplayRow := [
  ⟨⟨17612, 0, []⟩, ⟨17612, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20842)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 37721, 1, false, 6405⟩], 0x100000000000000000000000000⟩, 0⟩,
  ⟨⟨17882, 0, []⟩, ⟨17882, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16846)), 0, 0, 0, ((Nat.shiftLeft 1 5090) ||| (Nat.shiftLeft 1 5522)), 0, 0, 0, ((Nat.shiftLeft 1 8711)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11623) ||| (Nat.shiftLeft 1 12127))], [⟨(some 0), 19698, 12, false, 1386⟩, ⟨(some 1), 2780, 10, false, 1386⟩], 0x8000000000000000000000000001000000000010000000000200000000000000⟩, 0⟩,
  ⟨⟨19833, 0, []⟩, ⟨19833, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23466)), 0], [⟨(some 0), 17868, 12, false, 2587⟩], 0x8000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨29424, 0, []⟩, ⟨29424, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4581) ||| (Nat.shiftLeft 1 37674)), 0, 0, 0, 0, 0], [⟨(some 2), 29665, 9, false, 9294⟩, ⟨(some 4), 26442, 6, false, 9294⟩], 0xa00000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows9_7_checked : mhnbReplayRows9_7.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_7_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_7 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_7_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
