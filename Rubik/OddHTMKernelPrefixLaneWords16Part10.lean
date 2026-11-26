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

def prefixLaneWordRows16_10 : List SubgroupLaneWordRow := [
  ⟨289, [
    ⟨(289, 5041, 0), 15, 0x10d03050d4348d0a829⟩, ⟨(289, 5041, 1), 15, 0x10c169e04340c182da8⟩, ⟨(289, 5041, 2), 15, 0x10d030524412046a9a8⟩,
    ⟨(289, 5041, 3), 15, 0x1124434c13060169e06⟩, ⟨(289, 5041, 4), 15, 0x10d05c12d492046a9a8⟩, ⟨(289, 5041, 5), 15, 0x110181da44910d22206⟩,
    ⟨(289, 5041, 6), 15, 0x10c169e04590d0219a8⟩, ⟨(289, 5041, 7), 15, 0x10c169e04590d022c29⟩, ⟨(289, 5041, 8), 15, 0x10c16a9a15856182da8⟩,
    ⟨(289, 5041, 9), 15, 0x10c169e0434170219a8⟩, ⟨(289, 5041, 10), 15, 0x110181da4435016a606⟩, ⟨(289, 5041, 11), 15, 0x10c169e043417022c29⟩
  ], #v[0, ((1 <<< 5041)), ((1 <<< 5041)), 0, ((1 <<< 5041)), 0, ((1 <<< 5041)), 0, 0, ((1 <<< 5041)), 0, ((1 <<< 5041)), ((1 <<< 5041)), 0, 0, ((1 <<< 5041)), 0, ((1 <<< 5041)), ((1 <<< 5041)), 0, 0, ((1 <<< 5041)), 0, ((1 <<< 5041))]⟩
]

private theorem prefixLaneWordRows16_10_checked : prefixLaneWordRows16_10.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_10_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_10 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
