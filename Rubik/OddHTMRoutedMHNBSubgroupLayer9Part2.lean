module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_2 : List RawMixedReplayRow := [
  ⟨⟨1452, 0, []⟩, ⟨1452, #v[0, ((Nat.shiftLeft 1 28284)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28284)), 0, 0, 0, ((Nat.shiftLeft 1 28284)), 0, 0], [⟨(some 3), 4284, 0, true, 2076⟩, ⟨(some 4), 4555, 10, false, 1291⟩], 0x80000000001000000000000000000000000000000000000000000010000⟩, 0⟩,
  ⟨⟨1828, 0, []⟩, ⟨1828, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14731)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 2039, 0, false, 2039⟩], 0x100000000000000⟩, 0⟩,
  ⟨⟨1891, 0, []⟩, ⟨1891, #v[0, 0, 0, ((Nat.shiftLeft 1 17009)), 0, 0, 0, ((Nat.shiftLeft 1 37273)), 0, 0, ((Nat.shiftLeft 1 28970)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17013, 11, false, 6405⟩, ⟨(some 9), 32135, 3, false, 6113⟩], 0x1000000000080000000080000000000⟩, 0⟩,
  ⟨⟨1978, 0, []⟩, ⟨1978, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32140)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1886, 0, false, 1886⟩], 0x100000000000000⟩, 0⟩,
  ⟨⟨2039, 0, []⟩, ⟨2039, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9093)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 1343, 0, false, 1343⟩], 0x8000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2076, 0, []⟩, ⟨2076, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38358)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36272)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1785, 10, true, 1379⟩, ⟨(some 4), 4837, 10, false, 883⟩], 0x1000000000000000000000002000000000000⟩, 0⟩,
  ⟨⟨2158, 0, []⟩, ⟨2158, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31262)), 0, 0], [⟨(some 5), 22296, 12, true, 1422⟩], 0x200000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2252, 0, []⟩, ⟨2252, #v[0, 0, 0, ((Nat.shiftLeft 1 19957)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38201)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23957)), 0, 0, 0, 0], [⟨(some 3), 2780, 10, false, 1386⟩, ⟨(some 8), 2232, 0, false, 2232⟩], 0x200000000000000000000000800000000000000000040000000000⟩, 0⟩
]

private theorem mhnbReplayRows9_2_checked : mhnbReplayRows9_2.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_2_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_2 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
