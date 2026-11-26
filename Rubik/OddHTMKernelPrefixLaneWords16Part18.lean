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

def prefixLaneWordRows16_18 : List SubgroupLaneWordRow := [
  ⟨748, [
    ⟨(748, 8230, 0), 16, 0xc0d0334260c0c16a604⟩, ⟨(748, 8230, 1), 16, 0x234882202869a0882608⟩, ⟨(748, 8230, 2), 15, 0x35105c027685045c088⟩,
    ⟨(748, 8230, 3), 15, 0x3510305aa0c10d591a9⟩, ⟨(748, 8230, 4), 15, 0x3510305aa0c10d34088⟩, ⟨(748, 8230, 5), 16, 0x234882202922e0882089⟩,
    ⟨(748, 8230, 6), 15, 0x35105c02a8112d34088⟩, ⟨(748, 8230, 7), 15, 0x35105c02a8112d591a9⟩, ⟨(748, 8230, 8), 16, 0x23488225a9819a922489⟩,
    ⟨(748, 8230, 9), 15, 0x3521585aa0c1245c088⟩, ⟨(748, 8230, 10), 15, 0x3510305a723521311a9⟩, ⟨(748, 8230, 11), 15, 0x3510305aa0c1245c088⟩
  ], #v[0, ((1 <<< 8230)), ((1 <<< 8230)), 0, ((1 <<< 8230)), 0, ((1 <<< 8230)), 0, 0, ((1 <<< 8230)), 0, ((1 <<< 8230)), ((1 <<< 8230)), 0, 0, ((1 <<< 8230)), 0, ((1 <<< 8230)), ((1 <<< 8230)), 0, 0, ((1 <<< 8230)), 0, ((1 <<< 8230))]⟩,
  ⟨762, [
    ⟨(762, 1459, 0), 15, 0x10c1234c12410d5b489⟩, ⟨(762, 1459, 1), 15, 0x34266ae043410182db0⟩, ⟨(762, 1459, 2), 15, 0x110123501240cd40606⟩,
    ⟨(762, 1459, 3), 15, 0x110123501240cd4b42b⟩, ⟨(762, 1459, 4), 15, 0x342b0ac8d3112182db0⟩, ⟨(762, 1459, 5), 15, 0x112d81121235644342b⟩,
    ⟨(762, 1459, 6), 15, 0x10c1234c12412459208⟩, ⟨(762, 1459, 7), 15, 0x10c1234c12410d31208⟩, ⟨(762, 1459, 8), 15, 0x40cd33524491a60a426⟩,
    ⟨(762, 1459, 9), 15, 0x34880a02d4916d3348d⟩, ⟨(762, 1459, 10), 15, 0x10c12356d8112d5b489⟩, ⟨(762, 1459, 11), 15, 0x3524698296a42822c88⟩
  ], #v[((1 <<< 1459)), 0, 0, ((1 <<< 1459)), 0, ((1 <<< 1459)), 0, ((1 <<< 1459)), ((1 <<< 1459)), 0, ((1 <<< 1459)), 0, 0, ((1 <<< 1459)), ((1 <<< 1459)), 0, ((1 <<< 1459)), 0, 0, ((1 <<< 1459)), ((1 <<< 1459)), 0, ((1 <<< 1459)), 0]⟩
]

private theorem prefixLaneWordRows16_18_checked : prefixLaneWordRows16_18.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_18_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_18 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
