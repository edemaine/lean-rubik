module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch69 : List Nat := [
  0xd4736ab806d57, 0xd1336ae806d5d, 0xea7a26f016d60, 0x60f36b1006d62, 0x86c33fc826d65,
  0x62aa243016d6c, 0x82aa23d016d6e, 0xda736b8806d71, 0xf0236ba006d74, 0xdafb6be806d7d,
  0xde4b6bf806d7f, 0xd5ba264016d87, 0xd9236c5806d8b, 0xd9636c7806d8f, 0xd69a25f816d90,
  0x853225c016d94, 0x8bab3e1026d9a, 0x391a24d016d9c, 0xa74a246816d9f, 0xded36d0806da1,
  0xd4fb6d3006da6, 0xe20b6d4006da8, 0x8b736d5006daa, 0xe10b6d5806dab, 0x24ea072816db1,
  0xe7ca520836db2, 0x2732521036db4, 0x23ea07b816db7, 0x27ea07a016db9, 0x29ea077816dbe,
  0xdeb6e0006dc0, 0xceb6e0806dc1, 0x113a075016dc2, 0xe0b6e1806dc3, 0x983b6e5806dcb,
  0x96bb6e6806dcd, 0x57cb6e8006dd0, 0x19f36e9006dd2, 0x71bb6ea006dd4, 0x72bb6ea806dd5,
  0x5ca064016dde, 0x2aea064816ddf, 0x742088016de0, 0x83436f2806de5, 0x133a08b016de6,
  0x816b6f3806de7, 0x74bb6f6806ded, 0x70bb6f8006df0, 0x826b6fa006df4, 0x7f3b6fa806df5,
  0xd7938d1826df9, 0x21a07c016dfb, 0xf1e2513036dff, 0x5fb3700006e00, 0x1a1a085016e01,
  0x86eb701006e02, 0x714b702006e04, 0x7b3b704006e08, 0x8cbb704806e09, 0x2cea084816e0a,
  0x8fbb707806e0f, 0x4543709006e12, 0x803b70d806e1b, 0x7abb70f806e1f, 0x12f3711006e22,
  0x6743716006e2c, 0x23aa12f016e2e, 0xe12b88e826e31, 0xaa5a12c816e35, 0x81cb71b006e36,
  0xa95a129816e3b, 0x9feb71e806e3d, 0x122b720006e40, 0x55cb724006e48, 0xcdcb727806e4f,
  0x794a560036e50, 0xb35a11f816e51, 0xd85b72a006e54, 0x17aa118016e56, 0x94a213c816e59,
  0x2b4372d806e5b, 0xb95a140016e60, 0x38f2141016e62, 0x694b732006e64, 0xdb7a57f036e65,
  0xccbb734806e69, 0x2bab737006e6e, 0xb85a147816e6f, 0x6f42132016e71, 0x98a2130816e72,
  0xb01a13b816e76, 0xbd5a13a816e7b, 0xe35b73f806e7f, 0xe45b740806e81, 0xdc93741006e82,
  0xe46b742806e85, 0x65aa10e016e88, 0x3bca10d016e8b, 0x95a210c816e8d, 0xf192571036e8e,
  0x552b749006e92, 0xa55a114016e94, 0xdb238b1026e96, 0xb37b8b1826e97, 0xdf5b74e006e9c,
  0xba7b74e806e9d, 0x9b42568836e9f, 0x1e720ea016ea0, 0x1533751006ea2, 0x5f73755006eaa,
  0x80fb755806eab, 0xefb756006eac, 0x497b757806eaf, 0x5d720ed016eb2, 0x898b75a006eb4,
  0xa1aa0eb816eb7, 0xa2ab75c806eb9, 0x59cb75d006eba, 0x231a0e5816ebf, 0xd35b764006ec8,
  0xc8fb764806ec9, 0x3573765006eca, 0xa02b768806ed1, 0xbb5a101816ed3, 0x1f7376a006ed4,
  0x34ea4c3836ed6, 0x437376d006eda, 0xb97a107016ede]

theorem mhnbFullAnchorBatch69_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch69 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch69_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch69) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch69_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
