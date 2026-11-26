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

def prefixLaneWordRows16_123 : List SubgroupLaneWordRow := [
  ⟨17733, [
    ⟨(17733, 10223, 0), 16, 0x912169c896857022c28⟩, ⟨(17733, 10223, 1), 16, 0x90d021dab241100a486⟩, ⟨(17733, 10223, 2), 16, 0x90d021da6805016a60b⟩,
    ⟨(17733, 10223, 3), 16, 0x90d022a06691300a486⟩, ⟨(17733, 10223, 4), 16, 0x911009da90c16469828⟩, ⟨(17733, 10223, 5), 16, 0x911009da90c0d022c28⟩,
    ⟨(17733, 10223, 6), 16, 0x911009da8810c469828⟩, ⟨(17733, 10223, 7), 16, 0x90d021dab241216a086⟩, ⟨(17733, 10223, 8), 16, 0x30490491616a5a7699b0⟩,
    ⟨(17733, 10223, 9), 16, 0x911009da8810c46ae09⟩, ⟨(17733, 10223, 10), 16, 0x90d021da6805016a086⟩, ⟨(17733, 10223, 11), 16, 0x90d021dab241216a60b⟩
  ], #v[((1 <<< 10223)), 0, 0, ((1 <<< 10223)), 0, ((1 <<< 10223)), 0, ((1 <<< 10223)), ((1 <<< 10223)), 0, ((1 <<< 10223)), 0, 0, ((1 <<< 10223)), ((1 <<< 10223)), 0, ((1 <<< 10223)), 0, 0, ((1 <<< 10223)), ((1 <<< 10223)), 0, ((1 <<< 10223)), 0]⟩
]

private theorem prefixLaneWordRows16_123_checked : prefixLaneWordRows16_123.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_123_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_123 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_123_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
