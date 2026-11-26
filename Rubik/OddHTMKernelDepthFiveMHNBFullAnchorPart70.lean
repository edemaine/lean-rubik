module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch70 : List Nat := [
  0xba5a108816ee1, 0xadab771806ee3, 0xae73772806ee5, 0x5a7210b016ee6, 0x7c6b86f026ee7,
  0xa9a490836eea, 0xc9fb776806eed, 0xbf5a0ff816eee, 0xbe5a0ff016eef, 0xc05a0f9016ef5,
  0xb57377c006ef8, 0xe05b77e006efc, 0xaf7377e806efd, 0xdc4b780806f01, 0x2073782006f04,
  0xa433784006f08, 0xde5b784806f09, 0xa65a0d8016f0c, 0xbcb3788806f11, 0xb2a0d3016f16,
  0xdd5b78b806f17, 0x52b78c006f18, 0x2a0b78c806f19, 0x11fb790006f20, 0xad5a1a5816f23,
  0xae5a1a3816f26, 0x2b0b793806f27, 0xad921a2816f29, 0x2d0b796006f2c, 0x2c0b796806f2d,
  0x174b798006f30, 0x6dab79a006f34, 0xa14b79b806f37, 0x6dc25ee036f39, 0x7c43956026f3b,
  0x7ccb79e006f3c, 0x5ab379f006f3e, 0xb45a197016f40, 0x7c2a192016f42, 0xb55a191816f44,
  0x7c9a5f2036f47, 0x30437a5806f4b, 0x302a1b9016f52, 0xa9837a9806f53, 0x5bb37aa006f54,
  0xa9ea1bb816f57, 0xe7625c6036f64, 0x7a437b2806f65, 0x5db37b4006f68, 0x5e9a1b1016f69,
  0xc15a1ad016f6d, 0x8f337b7006f6e, 0xb6837b9806f73, 0xe7bb951026f75, 0x8c2184016f7c,
  0xec2184816f7d, 0x4ff37bf006f7e, 0xaf837c0806f81, 0xa3fb7c2006f84, 0xb5837c2806f85,
  0xbc837c6806f8d, 0xb8837c7806f8f, 0x7542162016f90, 0x6e437ca806f95, 0xb05a16b816f97,
  0x19337cc006f98, 0xb15a168816f9d, 0x4e7b7d0006fa0, 0x6d0b8ff026fa4, 0x4f7b7d3006fa6,
  0x99cb7d5006faa, 0xdb5b7d5806fab, 0x92ca157016fac, 0x34e215d016fae, 0x541a15d816faf,
  0x54b37db006fb6, 0xb6f37dc006fb8, 0xa2737dd006fba, 0xb65a156816fbb, 0x131a178016fc0,
  0x8ec37e1806fc3, 0xb32b7e4806fc9, 0xc773920826fcb, 0x7a337e7006fce, 0x6ba24fe036fcf,
  0x7a9a181816fd3, 0xc9837ea006fd4, 0x4dc216e816fd8, 0x8dc37ed806fdb, 0xd4eb7f1006fe2,
  0x724b7f2006fe4, 0x9bca4db036fe7, 0xd75b7f6006fec, 0xb81b7f7806fef, 0x4ec214a816ff1,
  0x76c2149816ff2, 0x8fc37f9806ff3, 0xa75a153816ff7, 0xa4f37fd006ffa, 0xa7f3800007000,
  0xb0f3800807001, 0xaa2a4f4837007, 0x78420ae817009, 0x31ca0ad01700b, 0x860b808007010,
  0x572b809007012, 0xac5a0b4017014, 0x880b80c807019, 0x870b80f80701f, 0x8a73810007020,
  0x39aa0a9017026, 0xd94b81580702b, 0xcbbb81780702f, 0x8a2399c027034, 0xda5b81a807035,
  0x604381d00703a, 0x847381e00703c, 0xcb83820807041, 0xd11b823007046, 0x312a0cd01704a,
  0xc44b82580704b, 0x8b23829007052, 0x394a0b9017054, 0xa71a0c3017057, 0xde8382c807059,
  0xe15b82f00705e, 0xe25b830007060, 0x8bc3985027062]

theorem mhnbFullAnchorBatch70_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch70 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch70_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch70) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch70_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
