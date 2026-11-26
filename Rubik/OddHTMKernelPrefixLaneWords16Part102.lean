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

def prefixLaneWordRows16_102 : List SubgroupLaneWordRow := [
  ⟨8791, [
    ⟨(8791, 5880, 0), 15, 0x4860c0e4685aa0c130⟩, ⟨(8791, 5880, 1), 15, 0x486691500b42a80530⟩, ⟨(8791, 5880, 3), 15, 0x4860b4e1691aa0b530⟩,
    ⟨(8791, 5880, 5), 15, 0x486690ed0b48a69130⟩, ⟨(8791, 5880, 6), 15, 0x4866854d0c02a81130⟩, ⟨(8791, 5880, 8), 15, 0x4860c1416860a23530⟩,
    ⟨(8791, 5880, 10), 15, 0x486684f00c08a68530⟩, ⟨(8791, 5880, 11), 15, 0x4860b5446920a24130⟩
  ], #v[0, ((1 <<< 5880)), ((1 <<< 5880)), 0, 0, 0, ((1 <<< 5880)), 0, 0, 0, 0, ((1 <<< 5880)), 0, 0, 0, ((1 <<< 5880)), 0, ((1 <<< 5880)), ((1 <<< 5880)), 0, 0, ((1 <<< 5880)), 0, 0]⟩
]

private theorem prefixLaneWordRows16_102_checked : prefixLaneWordRows16_102.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_102_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_102 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_102_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
