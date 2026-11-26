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

def prefixLaneWordRows16_0 : List SubgroupLaneWordRow := [
  ⟨1, [
    ⟨(1, 11649, 0), 15, 0x19a92188d434e1240c4⟩, ⟨(1, 11649, 1), 15, 0x10cd5c08782c266a5b0⟩, ⟨(1, 11649, 2), 15, 0x1110405a70a089219b0⟩,
    ⟨(1, 11649, 3), 15, 0x10d05350482e08219b0⟩, ⟨(1, 11649, 4), 15, 0x10cd5c08a6ac8b221b0⟩, ⟨(1, 11649, 5), 15, 0x10d0535048182882db0⟩,
    ⟨(1, 11649, 6), 15, 0x10cd3060a218266a5b0⟩, ⟨(1, 11649, 7), 15, 0x10cd306070988b221b0⟩, ⟨(1, 11649, 8), 15, 0x10cd306070ada6221b0⟩,
    ⟨(1, 11649, 9), 15, 0x10cd5c087819ab6a5b0⟩, ⟨(1, 11649, 10), 15, 0x11104b4876a42882db0⟩, ⟨(1, 11649, 11), 15, 0x10cd5c087819a6221b0⟩,
    ⟨(1, 18542, 0), 15, 0x4f0226043050d0a608⟩, ⟨(1, 18542, 1), 15, 0x4f021a06234d04060b⟩, ⟨(1, 18542, 2), 15, 0x4f021a06235644860b⟩,
    ⟨(1, 18542, 3), 15, 0x4f021a0b684c44860b⟩, ⟨(1, 18542, 4), 15, 0x1da15b56d440888248d⟩, ⟨(1, 18542, 5), 15, 0x4f021a0b6856d4c086⟩,
    ⟨(1, 18542, 6), 15, 0x54d0a0305850d0a608⟩, ⟨(1, 18542, 7), 15, 0x4f02208d3410182489⟩, ⟨(1, 18542, 8), 15, 0x54d0a5a15b5046a208⟩,
    ⟨(1, 18542, 9), 15, 0x1da131164406080a08d⟩, ⟨(1, 18542, 10), 15, 0x4f021a062356444086⟩, ⟨(1, 18542, 11), 15, 0x1a0122c890ac2624141⟩,
    ⟨(1, 24375, 0), 15, 0x110d410c12342b6988a⟩, ⟨(1, 24375, 1), 15, 0x501340c1505a16988b⟩, ⟨(1, 24375, 2), 15, 0x52d30561505a16ada6⟩,
    ⟨(1, 24375, 3), 15, 0x52d30561505a16988b⟩, ⟨(1, 24375, 4), 15, 0x52d5c1703b48d22c8b⟩, ⟨(1, 24375, 5), 15, 0x52d5c17054030099a6⟩,
    ⟨(1, 24375, 6), 15, 0x112131104805ab829a8⟩, ⟨(1, 24375, 7), 15, 0x52d304cd3c030099a6⟩, ⟨(1, 24375, 8), 15, 0x501340c1505a16ada6⟩,
    ⟨(1, 24375, 9), 15, 0x501590d03b48d22c8b⟩, ⟨(1, 24375, 10), 15, 0x501341703b48d22c8b⟩, ⟨(1, 24375, 11), 15, 0x5013417054030099a6⟩,
    ⟨(1, 26366, 0), 15, 0x4ed22488805305b488⟩, ⟨(1, 26366, 1), 15, 0x4ed21890491616ac8b⟩, ⟨(1, 26366, 2), 15, 0x4ed21890434c16ac8b⟩,
    ⟨(1, 26366, 3), 15, 0x4ed21890435700988b⟩, ⟨(1, 26366, 4), 15, 0x1da4340d04b4896a02d⟩, ⟨(1, 26366, 5), 15, 0x5500982d484d00ada6⟩,
    ⟨(1, 26366, 6), 15, 0x4ed221a9805305b488⟩, ⟨(1, 26366, 7), 15, 0x4ed221a824124585a9⟩, ⟨(1, 26366, 8), 15, 0x5500a4292412433488⟩,
    ⟨(1, 26366, 9), 15, 0x1da4340d0405a90a42d⟩, ⟨(1, 26366, 10), 15, 0x4ed221a82410d305a9⟩, ⟨(1, 26366, 11), 15, 0x21a12248b0a42823541⟩
  ], #v[0, (decodePositions 4 0xcdfc17cdc243702d81), (decodePositions 4 0xcdfc17cdc243702d81), 0, (decodePositions 4 0xcdfc17cdc243702d81), 0, (decodePositions 4 0xcdfc17cdc243702d81), 0, 0, (decodePositions 4 0xcdfc17cdc243702d81), 0, (decodePositions 4 0xcdfc17cdc243702d81), (decodePositions 4 0xcdfc17cdc243702d81), 0, 0, (decodePositions 4 0xcdfc17cdc243702d81), 0, (decodePositions 4 0xcdfc17cdc243702d81), (decodePositions 4 0xcdfc17cdc243702d81), 0, 0, (decodePositions 4 0xcdfc17cdc243702d81), 0, (decodePositions 4 0xcdfc17cdc243702d81)]⟩
]

private theorem prefixLaneWordRows16_0_checked : prefixLaneWordRows16_0.all (SubgroupLaneWordRow.check 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_0_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_0 c) :=
  savedLaneWordRows_sound prefixLaneWordRows16_0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
