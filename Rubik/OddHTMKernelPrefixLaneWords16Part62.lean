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

def prefixLaneWordRows16_62 : List SubgroupLaneWordRow := [
  ⟨5176, [
    ⟨(5176, 5161, 1), 15, 0x10cd22a01685500a5b0⟩, ⟨(5176, 5161, 2), 15, 0x10c181c8d0b541825b0⟩, ⟨(5176, 5161, 4), 15, 0x10c169c2d235416a5b0⟩,
    ⟨(5176, 5161, 5), 15, 0x10cd21da16914d225b0⟩, ⟨(5176, 5161, 6), 15, 0x10cd09e018114d0a5b0⟩, ⟨(5176, 5161, 7), 15, 0x10c16a88d24144825b0⟩,
    ⟨(5176, 5161, 9), 15, 0x10c18282d0c1446a5b0⟩, ⟨(5176, 5161, 10), 15, 0x10cd0a9a180550225b0⟩
  ], #v[0, 0, ((1 <<< 5161)), 0, ((1 <<< 5161)), 0, 0, 0, 0, ((1 <<< 5161)), 0, ((1 <<< 5161)), ((1 <<< 5161)), 0, 0, ((1 <<< 5161)), 0, 0, ((1 <<< 5161)), 0, 0, 0, 0, ((1 <<< 5161))]⟩,
  ⟨5177, [
    ⟨(5177, 11646, 0), 16, 0xa48b098890988b2350d⟩, ⟨(5177, 11646, 1), 16, 0x9a080a0866a208240d0⟩, ⟨(5177, 11646, 2), 16, 0x9a080a60b6a208240d0⟩,
    ⟨(5177, 11646, 3), 16, 0x9a080a60b6a20980570⟩, ⟨(5177, 11646, 4), 16, 0x9a096a42682489240d0⟩, ⟨(5177, 11646, 5), 16, 0x9a080a08b0a089240d0⟩,
    ⟨(5177, 11646, 6), 16, 0x9a080a0866a42880570⟩, ⟨(5177, 11646, 7), 16, 0x9a096a20b6a20980570⟩, ⟨(5177, 11646, 8), 16, 0x9a080a08b0a60980570⟩,
    ⟨(5177, 11646, 9), 16, 0x9a080a0866a20980570⟩, ⟨(5177, 11646, 10), 16, 0x9a096a20b6a42880570⟩, ⟨(5177, 11646, 11), 16, 0x9a080a6062202880570⟩
  ], #v[0, ((1 <<< 11646)), ((1 <<< 11646)), 0, ((1 <<< 11646)), 0, ((1 <<< 11646)), 0, 0, ((1 <<< 11646)), 0, ((1 <<< 11646)), ((1 <<< 11646)), 0, 0, ((1 <<< 11646)), 0, ((1 <<< 11646)), ((1 <<< 11646)), 0, 0, ((1 <<< 11646)), 0, ((1 <<< 11646))]⟩
]

private theorem prefixLaneWordRows16_62_checked : prefixLaneWordRows16_62.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_62_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_62 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_62_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
