module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_6 : List RawMixedReplayRow := [
  ⟨⟨8929, 0, []⟩, ⟨8929, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12717) ||| (Nat.shiftLeft 1 19620) ||| (Nat.shiftLeft 1 37125)), 0, 0, ((Nat.shiftLeft 1 20811)), 0, 0, ((Nat.shiftLeft 1 34207)), 0], [⟨(some 0), 8613, 2, false, 6405⟩, ⟨(some 1), 13983, 6, false, 6405⟩, ⟨(some 7), 29191, 9, true, 9286⟩, ⟨(some 8), 39120, 12, false, 3978⟩], 0x400000000080000030200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9055, 0, []⟩, ⟨9055, #v[0, 0, 0, ((Nat.shiftLeft 1 17101)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6392)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6392)), 0, 0, 0, 0], [⟨(some 0), 8488, 2, false, 6987⟩, ⟨(some 1), 14119, 4, false, 6987⟩], 0x40000000000000800000000000000000000000000000800000000⟩, 0⟩,
  ⟨⟨9294, 0, []⟩, ⟨9294, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14980)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 6542, 6, false, 1291⟩], 0x100000000000000000000000⟩, 0⟩,
  ⟨⟨9639, 0, []⟩, ⟨9639, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10488) ||| (Nat.shiftLeft 1 27813)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 35557, 2, true, 165⟩, ⟨(some 9), 9406, 7, true, 165⟩], 0x60000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨12316, 0, []⟩, ⟨12316, #v[0, 0, 0, ((Nat.shiftLeft 1 9438)), 0, 0, ((Nat.shiftLeft 1 40170)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 496)), 0, 0, 0, 0, 0], [⟨(some 2), 32980, 6, true, 5854⟩, ⟨(some 5), 13276, 10, true, 5854⟩, ⟨(some 9), 21400, 7, false, 7408⟩], 0x1000000000000000000000000000000000200000080000000000⟩, 0⟩,
  ⟨⟨12866, 0, []⟩, ⟨12866, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36776)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 17804, 14, true, 9286⟩], 0x400000000000000000000⟩, 0⟩,
  ⟨⟨12928, 0, []⟩, ⟨12928, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18168)), 0, 0, 0, 0, ((Nat.shiftLeft 1 30721)), 0, 0], [⟨(some 0), 14695, 9, false, 9286⟩], 0x10000000000000200000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨16532, 0, []⟩, ⟨16532, #v[0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xaf241286c1165820d2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8907) ||| (Nat.shiftLeft 1 25394) ||| (Nat.shiftLeft 1 34218)), 0, 0, 0], [⟨(some 0), 16128, 5, true, 308⟩, ⟨(some 1), 692, 0, true, 308⟩, ⟨(some 8), 26010, 8, false, 17882⟩, ⟨(some 9), 17882, 0, false, 17882⟩], 0x406000000000000000000000000000000000c040000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows9_6_checked : mhnbReplayRows9_6.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_6_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_6 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
