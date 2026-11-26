module

public import Rubik.OddHTMKernelPhaseLaneWordsCompact
public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordRows16_125 : List SubgroupLaneWordRow := [
  ⟨17930, [
    ⟨(17930, 31295, 0), 15, 0x202782e0a2348d3408d⟩, ⟨(17930, 31295, 1), 15, 0x1a0a2260a2348d3408d⟩, ⟨(17930, 31295, 2), 16, 0x240268288682c2d221a9⟩,
    ⟨(17930, 31295, 3), 15, 0x2c878220a2348d3408d⟩, ⟨(17930, 31295, 4), 16, 0x2402681c2669a016a5a9⟩, ⟨(17930, 31295, 5), 16, 0x2402b229a62182d22488⟩,
    ⟨(17930, 31295, 6), 15, 0x1a070a5a72348d3408d⟩, ⟨(17930, 31295, 7), 15, 0x202a69887806015b490⟩, ⟨(17930, 31295, 8), 15, 0x1a070a02a806015b490⟩,
    ⟨(17930, 31295, 9), 15, 0x20278182a806015b490⟩, ⟨(17930, 31295, 10), 16, 0x2402b21e060ada482088⟩, ⟨(17930, 31295, 11), 16, 0x2402681c2b0ada482088⟩
  ], #v[((1 <<< 31295)), 0, 0, ((1 <<< 31295)), 0, ((1 <<< 31295)), 0, ((1 <<< 31295)), ((1 <<< 31295)), 0, ((1 <<< 31295)), 0, 0, ((1 <<< 31295)), ((1 <<< 31295)), 0, ((1 <<< 31295)), 0, 0, ((1 <<< 31295)), ((1 <<< 31295)), 0, ((1 <<< 31295)), 0]⟩
]

private theorem prefixLaneWordRows16_125_checked : prefixLaneWordRows16_125.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_125_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_125 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_125_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
