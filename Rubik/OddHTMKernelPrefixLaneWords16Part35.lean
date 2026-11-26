module

public import Rubik.OddHTMKernelPhaseLaneWords
public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordRows16_35 : List SubgroupLaneWordRow := [
  ⟨1390, [
    ⟨(1390, 20809, 0), 16, 0x912d4c101385a981887⟩, ⟨(1390, 20809, 1), 16, 0x9101491103c0286982a⟩, ⟨(1390, 20809, 2), 16, 0x910149121512080ac87⟩,
    ⟨(1390, 20809, 3), 16, 0x9101491103c02922c2a⟩, ⟨(1390, 20809, 4), 16, 0x9101435303c0286982a⟩, ⟨(1390, 20809, 5), 16, 0x912d4c12d540286982a⟩,
    ⟨(1390, 20809, 6), 16, 0x910143504392096982a⟩, ⟨(1390, 20809, 7), 16, 0x9101435305348881887⟩, ⟨(1390, 20809, 8), 16, 0x910143504505a822c2a⟩,
    ⟨(1390, 20809, 9), 16, 0x910149121385a822c2a⟩, ⟨(1390, 20809, 10), 16, 0x9101435303c02922c2a⟩, ⟨(1390, 20809, 11), 16, 0x910143504392080ac87⟩
  ], #v[0, ((1 <<< 20809)), ((1 <<< 20809)), 0, ((1 <<< 20809)), 0, ((1 <<< 20809)), 0, 0, ((1 <<< 20809)), 0, ((1 <<< 20809)), ((1 <<< 20809)), 0, 0, ((1 <<< 20809)), 0, ((1 <<< 20809)), ((1 <<< 20809)), 0, 0, ((1 <<< 20809)), 0, ((1 <<< 20809))]⟩
]

private theorem prefixLaneWordRows16_35_checked : prefixLaneWordRows16_35.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_35_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_35 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_35_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
