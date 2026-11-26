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

def prefixLaneWordRows16_121 : List SubgroupLaneWordRow := [
  ⟨16149, [
    ⟨(16149, 11657, 0), 16, 0x9a04486096c08d4b521⟩, ⟨(16149, 11657, 1), 16, 0x3c02b21c296c08922da8⟩, ⟨(16149, 11657, 2), 16, 0xa02d234c4699a90c0c1⟩,
    ⟨(16149, 11657, 3), 16, 0xa4903120b6c02d310c1⟩, ⟨(16149, 11657, 4), 16, 0xa02d2356d0ae0868561⟩, ⟨(16149, 11657, 5), 16, 0xa1a4305300a5a4810c1⟩,
    ⟨(16149, 11657, 6), 16, 0x9a044056d0ae0469101⟩, ⟨(16149, 11657, 7), 16, 0x9830241048220b0b501⟩, ⟨(16149, 11657, 8), 16, 0xa49031206091a434161⟩,
    ⟨(16149, 11657, 9), 16, 0x9830241300a5a680521⟩, ⟨(16149, 11657, 10), 16, 0x311245b424590e4405a7⟩, ⟨(16149, 11657, 11), 16, 0x224890b524821b0240c1⟩
  ], #v[0, ((1 <<< 11657)), ((1 <<< 11657)), 0, ((1 <<< 11657)), 0, ((1 <<< 11657)), 0, 0, ((1 <<< 11657)), 0, ((1 <<< 11657)), ((1 <<< 11657)), 0, 0, ((1 <<< 11657)), 0, ((1 <<< 11657)), ((1 <<< 11657)), 0, 0, ((1 <<< 11657)), 0, ((1 <<< 11657))]⟩,
  ⟨16244, [
    ⟨(16244, 11663, 0), 16, 0x6848621e09824303b510⟩, ⟨(16244, 11663, 1), 16, 0x6848669e015c121540d0⟩, ⟨(16244, 11663, 2), 16, 0x6848621e082208d53510⟩,
    ⟨(16244, 11663, 3), 16, 0x68486229a96a48d53510⟩, ⟨(16244, 11663, 4), 16, 0x68486229a96a1a150530⟩, ⟨(16244, 11663, 5), 16, 0x684866a9a45b4c43b530⟩,
    ⟨(16244, 11663, 6), 16, 0x6848621e082260438530⟩, ⟨(16244, 11663, 7), 16, 0x6848621e098220438530⟩, ⟨(16244, 11663, 8), 16, 0x684866a9a45b50d50570⟩,
    ⟨(16244, 11663, 9), 16, 0x6848809e060982d534d0⟩, ⟨(16244, 11663, 10), 16, 0x68486229a80a5a150530⟩, ⟨(16244, 11663, 11), 16, 0x6848669e015c11038570⟩
  ], #v[((1 <<< 11663)), 0, 0, ((1 <<< 11663)), 0, ((1 <<< 11663)), 0, ((1 <<< 11663)), ((1 <<< 11663)), 0, ((1 <<< 11663)), 0, 0, ((1 <<< 11663)), ((1 <<< 11663)), 0, ((1 <<< 11663)), 0, 0, ((1 <<< 11663)), ((1 <<< 11663)), 0, ((1 <<< 11663)), 0]⟩
]

private theorem prefixLaneWordRows16_121_checked : prefixLaneWordRows16_121.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_121_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_121 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_121_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
