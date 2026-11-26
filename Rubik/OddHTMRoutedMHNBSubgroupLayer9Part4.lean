module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_4 : List RawMixedReplayRow := [
  ⟨⟨5903, 0, []⟩, ⟨5903, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1796)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8726, 9, false, 883⟩], 0x1000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6205, 0, []⟩, ⟨6205, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27103)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27103)), 0, 0, 0, 0], [⟨(some 1), 10521, 2, false, 1383⟩], 0x80000000000000002000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6310, 0, []⟩, ⟨6310, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14962)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6197, 4, true, 1379⟩], 0x8000000000000000000000000000⟩, 0⟩,
  ⟨⟨6346, 0, []⟩, ⟨6346, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3740)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6158, 6, true, 1193⟩], 0x100000000000000⟩, 0⟩,
  ⟨⟨6611, 0, []⟩, ⟨6611, #v[0, 0, 0, ((Nat.shiftLeft 1 11453) ||| (Nat.shiftLeft 1 32128)), 0, ((Nat.shiftLeft 1 10764) ||| (Nat.shiftLeft 1 16310)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16310)), 0, 0, 0, ((Nat.shiftLeft 1 18729)), 0, ((Nat.shiftLeft 1 32128)), 0, ((Nat.shiftLeft 1 17145) ||| (Nat.shiftLeft 1 19463)), 0, 0], [⟨(some 4), 9968, 15, true, 1312⟩, ⟨(some 5), 1709, 10, true, 1312⟩, ⟨(some 6), 22013, 4, false, 5441⟩, ⟨(some 8), 38875, 2, true, 5441⟩, ⟨(some 9), 6994, 7, true, 5441⟩], 0x3000008000010000000000020000000000000000000021000090000000000⟩, 0⟩,
  ⟨⟨6615, 0, []⟩, ⟨6615, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20807)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36274)), ((Nat.shiftLeft 1 22075)), 0, (decodePositions 4 0x1291a19a9829ef04ab3), 0, 0, ((Nat.shiftLeft 1 33034)), 0, 0, ((Nat.shiftLeft 1 18195) ||| (Nat.shiftLeft 1 24061)), 0], [⟨(some 0), 6611, 0, false, 6611⟩, ⟨(some 1), 10935, 3, false, 6611⟩, ⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x1010000004000000020600080100000000000000020000000000000000000000⟩, 0⟩,
  ⟨⟨6773, 0, []⟩, ⟨6773, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23739)), 0], [⟨(some 3), 8950, 6, false, 6164⟩], 0x40000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6950, 0, []⟩, ⟨6950, #v[((Nat.shiftLeft 1 29904)), 0, ((Nat.shiftLeft 1 38716)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29788)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩], 0x800000000000000000000000000000000000800002⟩, 0⟩
]

private theorem mhnbReplayRows9_4_checked : mhnbReplayRows9_4.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_4_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_4 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
