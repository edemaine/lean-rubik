module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch39 : List Nat := [
  0x1191eea803dd5, 0xad0bb0b013dd7, 0x2c59eec803dd9, 0xae0bb09813ddb, 0x2d59eee003ddc,
  0xadfbb08013ddd, 0x85233e4013de0, 0xd6ab3e7813de7, 0xc241ef5803deb, 0xc219ef7803def,
  0xd5933ec013df0, 0x9119efc803df9, 0x6aa9efe003dfc, 0x27c9f00003e00, 0xf35b3d9813e01,
  0x6249f03003e06, 0xe2933e0013e09, 0xdaab3e3813e0b, 0x8bab3e1013e0e, 0x2741f09803e13,
  0x4ba1f0a803e15, 0x33c9f0c003e18, 0x86fb6a3033e1a, 0x428b3d2813e1d, 0x4b31f0f003e1e,
  0x608b3d5813e23, 0x578b3d7013e26, 0x82c1f15803e2b, 0x62c1f16803e2d, 0x8249f18003e30,
  0xda933f8813e32, 0x2d99f1a803e35, 0xde1b3fb813e3e, 0x3341f21803e43, 0x86c33fc813e45,
  0x91a9f23003e46, 0x2d29f25003e4a, 0x6a19f26003e4c, 0x86736ab033e4d, 0xc379f2a803e55,
  0xd4c33ff813e57, 0x5d43385813e5a, 0x6429f2e003e5c, 0xeab338e013e61, 0x6449f32003e64,
  0x5c2b389013e6a, 0xd44b387813e6f, 0xb5ab369813e75, 0xbd3b68c833e76, 0xb3ea2d9823e7b,
  0x4ae1f3e803e7d, 0xc7fb368813e7f, 0xeec9f40803e81, 0xbdcb364813e85, 0x75a1f44803e89,
  0x2843355813e8a, 0x6841f46003e8c, 0x9fa9f47803e8f, 0x8b8b669833e91, 0x4a31f4b003e96,
  0xd3335a013e98, 0xee19f4c803e99, 0x1ea9f4d003e9a, 0x618b359813e9b, 0x7fa1f51803ea3,
  0xe4c337f813ea6, 0x9f41f53803ea7, 0xb62b37e813eaa, 0x2c99f56803ead, 0x2c49f57003eae,
  0xd333381813eb0, 0xa03a2bb023eb5, 0x864b37b013eb7, 0xbdf3673833eb9, 0x1e41f5d003eba,
  0x7571f5f003ebe, 0x63cb370013ec0, 0xcc33373813ec7, 0xef0b374813ec9, 0x7f71f67003ece,
  0xec3333a813ed3, 0xafab33b813ed5, 0xbfcb334813ed8, 0x4b71f6d003eda, 0x4be1f6e803edd,
  0x86bb599033ede, 0x2719f71803ee3, 0x33a9f73003ee6, 0x75e1f74803ee9, 0x1ec9f75003eea,
  0xa13334c013eeb, 0x9fc9f77803eef, 0x4a71f79003ef2, 0x6819f7a003ef4, 0x9f3334f013ef8,
  0xee41f7c803ef9, 0x5e7334a013efa, 0x8beb5a1833eff, 0x10a9f80003f00, 0xb2d1f85803f0b,
  0xb291f87803f0f, 0x1033319013f14, 0x8919f8c803f19, 0xafd3340813f24, 0xaed1f93803f27,
  0x5f6b58f033f29, 0xe0cb33d813f2b, 0xec91f97803f2f, 0x5871f98003f30, 0xe779f99003f32,
  0xc6ab326813f37, 0xbecb325813f38, 0xc679fa0003f40, 0x5fcb580033f41, 0x11ab327013f42,
  0x5dcb328013f44, 0x2971fa3003f46, 0x9141fa4803f49, 0x39432f5013f4b, 0x8bca299023f50,
  0x6229fa9003f52, 0x6ac9faa003f54, 0xa72b2fa813f59, 0x27a9faf003f5e, 0xf3022a1823f5f,
  0xb08b2ec813f62, 0x54cb2ec013f63, 0x6ca9fb5003f6a]

theorem mhnbFullAnchorBatch39_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch39 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch39_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch39) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch39_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
