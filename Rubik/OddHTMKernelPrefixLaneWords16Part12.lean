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

def prefixLaneWordRows16_12 : List SubgroupLaneWordRow := [
  ⟨297, [
    ⟨(297, 18789, 0), 16, 0xc101821a66a02b804cb⟩, ⟨(297, 18789, 1), 15, 0x2e0621db02356d5912d⟩, ⟨(297, 18789, 2), 15, 0x182682824685613112d⟩,
    ⟨(297, 18789, 3), 15, 0x182681c24811645c10d⟩, ⟨(297, 18789, 4), 15, 0x6080c1245b501305aa⟩, ⟨(297, 18789, 5), 15, 0x6080c1245b52d585aa⟩,
    ⟨(297, 18789, 6), 15, 0x6080c10d33501305aa⟩, ⟨(297, 18789, 7), 15, 0x6080c10d5851059207⟩, ⟨(297, 18789, 8), 15, 0x6080c10d3352d585aa⟩,
    ⟨(297, 18789, 9), 15, 0x182682824684cd3410d⟩, ⟨(297, 18789, 10), 15, 0x6080c1243112431207⟩, ⟨(297, 18789, 11), 16, 0x988821c8d4c08722029⟩,
    ⟨(297, 24660, 0), 16, 0x91a68182924104590ed⟩, ⟨(297, 24660, 1), 16, 0x91a682e0969124590ed⟩, ⟨(297, 24660, 2), 16, 0x91ab22c88805103054d⟩,
    ⟨(297, 24660, 3), 16, 0xc0c469a08099a4410e4⟩, ⟨(297, 24660, 4), 16, 0x91a68182869124590ed⟩, ⟨(297, 24660, 5), 16, 0x91ab21a096910d310ed⟩,
    ⟨(297, 24660, 6), 16, 0x91a681829241303054d⟩, ⟨(297, 24660, 7), 16, 0x91a682e096910d310ed⟩, ⟨(297, 24660, 8), 16, 0x91a6818286910d310ed⟩,
    ⟨(297, 24660, 9), 16, 0xc10d311aa6ac866a42d⟩, ⟨(297, 24660, 10), 16, 0x91ab21a080b5015854d⟩, ⟨(297, 24660, 11), 16, 0xc10d311aa69a062202d⟩
  ], #v[((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 24660)), ((1 <<< 18789)), ((1 <<< 24660)), ((1 <<< 18789))]⟩
]

private theorem prefixLaneWordRows16_12_checked : prefixLaneWordRows16_12.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_12_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_12 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
