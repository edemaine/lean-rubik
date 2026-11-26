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

def prefixLaneWordRows16_37 : List SubgroupLaneWordRow := [
  ⟨1424, [
    ⟨(1424, 6719, 0), 16, 0xc02682c2881a0449150⟩, ⟨(1424, 6719, 1), 16, 0xb52d5c12454090221a6⟩, ⟨(1424, 6719, 2), 16, 0xb5013412454090221a6⟩,
    ⟨(1424, 6719, 3), 16, 0xb52d30530506018208b⟩, ⟨(1424, 6719, 4), 16, 0xb52d30504540902248b⟩, ⟨(1424, 6719, 5), 16, 0xb60a698280c101591ab⟩,
    ⟨(1424, 6719, 6), 16, 0xb50134124540902248b⟩, ⟨(1424, 6719, 7), 16, 0xb60781889811105b426⟩, ⟨(1424, 6719, 8), 16, 0xb5013410d511a46a5a6⟩,
    ⟨(1424, 6719, 9), 16, 0xb5013410d386018208b⟩, ⟨(1424, 6719, 10), 16, 0xb501591013c090221a6⟩, ⟨(1424, 6719, 11), 16, 0xb60781888235305b426⟩
  ], #v[((1 <<< 6719)), 0, 0, ((1 <<< 6719)), 0, ((1 <<< 6719)), 0, ((1 <<< 6719)), ((1 <<< 6719)), 0, ((1 <<< 6719)), 0, 0, ((1 <<< 6719)), ((1 <<< 6719)), 0, ((1 <<< 6719)), 0, 0, ((1 <<< 6719)), ((1 <<< 6719)), 0, ((1 <<< 6719)), 0]⟩
]

private theorem prefixLaneWordRows16_37_checked : prefixLaneWordRows16_37.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_37_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_37 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_37_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
