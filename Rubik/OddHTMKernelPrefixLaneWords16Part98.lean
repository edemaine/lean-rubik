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

def prefixLaneWordRows16_98 : List SubgroupLaneWordRow := [
  ⟨8153, [
    ⟨(8153, 6761, 0), 16, 0x920609c296a42d4c161⟩, ⟨(8153, 6761, 1), 16, 0x920609c280a601490c1⟩, ⟨(8153, 6761, 2), 16, 0x920b829a86a201490c1⟩,
    ⟨(8153, 6761, 3), 16, 0x341013120122024829a6⟩, ⟨(8153, 6761, 4), 16, 0x92060a8882202d4c161⟩, ⟨(8153, 6761, 5), 16, 0x920609c296a42d410c1⟩,
    ⟨(8153, 6761, 6), 16, 0x311a1219a68048782608⟩, ⟨(8153, 6761, 7), 16, 0x920609c296a201490c1⟩, ⟨(8153, 6761, 8), 16, 0x92060a8882202d410c1⟩,
    ⟨(8153, 6761, 9), 16, 0x311a1224876c02b21a08⟩, ⟨(8153, 6761, 10), 16, 0x920b81e08821a444161⟩, ⟨(8153, 6761, 11), 16, 0x920b829a92202d410c1⟩
  ], #v[((1 <<< 6761)), 0, 0, ((1 <<< 6761)), 0, ((1 <<< 6761)), 0, ((1 <<< 6761)), ((1 <<< 6761)), 0, ((1 <<< 6761)), 0, 0, ((1 <<< 6761)), ((1 <<< 6761)), 0, ((1 <<< 6761)), 0, 0, ((1 <<< 6761)), ((1 <<< 6761)), 0, ((1 <<< 6761)), 0]⟩
]

private theorem prefixLaneWordRows16_98_checked : prefixLaneWordRows16_98.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_98_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_98 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_98_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
