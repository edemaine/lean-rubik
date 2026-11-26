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

def prefixLaneWordRows16_108 : List SubgroupLaneWordRow := [
  ⟨9311, [
    ⟨(9311, 8064, 0), 16, 0x21da80b54d4b4c14b48b⟩, ⟨(9311, 8064, 1), 15, 0x248d41208811016a607⟩, ⟨(9311, 8064, 2), 15, 0x1c90306062416140608⟩,
    ⟨(9311, 8064, 3), 15, 0x1c905c0866917048608⟩, ⟨(9311, 8064, 4), 15, 0x1c905c08b0b4d048608⟩, ⟨(9311, 8064, 5), 15, 0x21a1492090c124825aa⟩,
    ⟨(9311, 8064, 6), 15, 0x1c905c086690c140608⟩, ⟨(9311, 8064, 7), 15, 0x21a14056d219a133487⟩, ⟨(9311, 8064, 8), 15, 0x1c903060b690c140608⟩,
    ⟨(9311, 8064, 9), 15, 0x248d490c16ae043402a⟩, ⟨(9311, 8064, 10), 15, 0x1c903060b6917044089⟩, ⟨(9311, 8064, 11), 15, 0x21a1404c482da133487⟩
  ], #v[0, ((1 <<< 8064)), ((1 <<< 8064)), 0, ((1 <<< 8064)), 0, ((1 <<< 8064)), 0, 0, ((1 <<< 8064)), 0, ((1 <<< 8064)), ((1 <<< 8064)), 0, 0, ((1 <<< 8064)), 0, ((1 <<< 8064)), ((1 <<< 8064)), 0, 0, ((1 <<< 8064)), 0, ((1 <<< 8064))]⟩
]

private theorem prefixLaneWordRows16_108_checked : prefixLaneWordRows16_108.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_108_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_108 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_108_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
