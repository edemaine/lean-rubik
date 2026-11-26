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

def prefixLaneWordRows16_39 : List SubgroupLaneWordRow := [
  ⟨1451, [
    ⟨(1451, 5170, 0), 16, 0x6a886812043c12d5c110⟩, ⟨(1451, 5170, 1), 16, 0x39209805414050d225a4⟩, ⟨(1451, 5170, 2), 16, 0x385a6092043112d0a607⟩,
    ⟨(1451, 5170, 3), 16, 0x6a886812043c10159130⟩, ⟨(1451, 5170, 4), 16, 0x385a6092045b521821aa⟩, ⟨(1451, 5170, 5), 16, 0x392082415048524821a4⟩,
    ⟨(1451, 5170, 6), 16, 0x385ab6c08d33521821aa⟩, ⟨(1451, 5170, 7), 16, 0x39208241504850d225a4⟩, ⟨(1451, 5170, 8), 16, 0x39208241504412d225a4⟩,
    ⟨(1451, 5170, 9), 16, 0x385ab6c08d585046a207⟩, ⟨(1451, 5170, 10), 16, 0x385a6092045b510225aa⟩, ⟨(1451, 5170, 11), 16, 0x385a60920431101821aa⟩
  ], #v[((1 <<< 5170)), 0, 0, ((1 <<< 5170)), 0, ((1 <<< 5170)), 0, ((1 <<< 5170)), ((1 <<< 5170)), 0, ((1 <<< 5170)), 0, 0, ((1 <<< 5170)), ((1 <<< 5170)), 0, ((1 <<< 5170)), 0, 0, ((1 <<< 5170)), ((1 <<< 5170)), 0, ((1 <<< 5170)), 0]⟩
]

private theorem prefixLaneWordRows16_39_checked : prefixLaneWordRows16_39.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_39_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_39 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
