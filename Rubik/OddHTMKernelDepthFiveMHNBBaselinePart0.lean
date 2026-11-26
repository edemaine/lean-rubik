module

public import Rubik.OddHTMKernelDepthFiveMHNBPackedRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbBaselinePackets0 : List MHNBRowPacket := [
  ⟨64, 2, 2, 0x40688780100000000400002000, false⟩,
  ⟨79, 2, 2, 0x8ab6889b81000000004f0002780, false⟩,
  ⟨91, 2, 2, 0x5f93889e81000000005b0002d80, false⟩,
  ⟨112, 2, 2, 0x354608a60100000000408003800, false⟩,
  ⟨145, 2, 2, 0x464509338100000000910004880, false⟩,
  ⟨175, 2, 2, 0x462509278100000000af0005780, false⟩,
  ⟨177, 2, 2, 0x466509288100000000b10005880, false⟩,
  ⟨197, 2, 2, 0x1c65094a0100000000c50006280, false⟩,
  ⟨206, 2, 2, 0x4925094b0100000000bed806700, false⟩,
  ⟨218, 2, 2, 0x149a09558100000000d2d806d00, false⟩,
  ⟨237, 2, 2, 0x47b509580100000000b9d807680, false⟩,
  ⟨254, 2, 2, 0x47cd090701000000002e7807f00, false⟩,
  ⟨271, 2, 2, 0x522608f48100000000af5808780, false⟩,
  ⟨291, 2, 2, 0x2fe508e98100000001230009180, false⟩,
  ⟨298, 2, 2, 0x3baf88ed01000000012a0009500, false⟩,
  ⟨302, 2, 2, 0x2fe788ef01000000012a5809700, false⟩
]

theorem mhnbBaselinePackets0_checked :
    mhnbBaselinePackets0.all (fun packet => packet.check mhnbBasePrior (fun _ _ => 0)) = true := by
  decide +kernel

theorem mhnbBaselinePackets0_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbBaselinePackets0.map MHNBRowPacket.corner) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbPackedRows_sound m mhnbBasePrior_sound (fun c => mhnbSharedRepairs_sound m c false)
    mhnbBaselinePackets0_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
