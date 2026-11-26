module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_3 : List RawMixedReplayRow := [
  ⟨⟨2587, 0, []⟩, ⟨2587, #v[((Nat.shiftLeft 1 26741)), 0, 0, ((Nat.shiftLeft 1 12063) ||| (Nat.shiftLeft 1 26741) ||| (Nat.shiftLeft 1 40049)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35914)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4875, 10, false, 165⟩, ⟨(some 4), 2536, 10, false, 1828⟩, ⟨(some 8), 2281, 0, false, 2281⟩], 0x10000000000000000000000000040400000200⟩, 0⟩,
  ⟨⟨2604, 0, []⟩, ⟨2604, #v[0, ((Nat.shiftLeft 1 13779)), 0, ((Nat.shiftLeft 1 3791)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37494)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2624, 10, false, 1111⟩, ⟨(some 8), 2361, 0, false, 2361⟩, ⟨(some 9), 31406, 9, false, 3767⟩], 0x1000000000000000000040000004000⟩, 0⟩,
  ⟨⟨3094, 0, []⟩, ⟨3094, #v[0, 0, 0, ((Nat.shiftLeft 1 32461)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3773, 10, true, 165⟩], 0x400000000⟩, 0⟩,
  ⟨⟨3624, 0, []⟩, ⟨3624, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15120)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3600)), 0, 0, 0, 0, 0], [⟨(some 2), 4837, 10, false, 883⟩, ⟨(some 4), 883, 0, false, 883⟩], 0x200000000000000000000000000000000800000000000000000⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[((Nat.shiftLeft 1 26503)), 0, 0, ((Nat.shiftLeft 1 34823) ||| (Nat.shiftLeft 1 38386)), 0, (decodePositions 6 0x4bf2887050e370182d80b2f80f61), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5727) ||| (Nat.shiftLeft 1 24821) ||| (Nat.shiftLeft 1 34565)), 0, 0, ((Nat.shiftLeft 1 27586)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5622, 0, false, 5622⟩, ⟨(some 1), 11920, 0, false, 11920⟩], 0x200000003000000000000000000000300000400000002⟩, 0⟩,
  ⟨⟨5622, 0, []⟩, ⟨5622, #v[0, 0, 0, ((Nat.shiftLeft 1 15516)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12103, 3, false, 5441⟩], 0x800000000⟩, 0⟩,
  ⟨⟨5821, 0, []⟩, ⟨5821, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2097)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9188, 11, true, 7124⟩], 0x1000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5854, 0, []⟩, ⟨5854, #v[0, ((Nat.shiftLeft 1 32301)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11718)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 4), 6615, 0, false, 6615⟩], 0x2000000000000000000000000000000000000000004000⟩, 0⟩
]

private theorem mhnbReplayRows9_3_checked : mhnbReplayRows9_3.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_3_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_3 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_3_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
