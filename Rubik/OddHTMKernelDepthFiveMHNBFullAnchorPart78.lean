module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch78 : List Nat := [
  0x86d0589827ba5, 0xafc3dd3807ba7, 0x5f50579827ba9, 0x37c3dd6807bad, 0xc57bcb2817bb0,
  0xe7b3cb2017bb1, 0x5c9bdda807bb5, 0xad23ddb007bb6, 0x5f804e6837bb9, 0xbbb3cad817bbb,
  0xc5c3ddf007bbe, 0x5bbbde4807bc9, 0x3ebc0e9817bcb, 0x30bc0e7817bce, 0x2fbbde7807bcf,
  0x401bde9807bd3, 0x1cbbdec007bd8, 0x3cbc0c5817bdd, 0x1dbbdef007bde, 0x3dbbdef807bdf,
  0x25bbdf2807be5, 0x26bbdf4007be8, 0x56bbdf6007bec, 0x55bc0c0817bed, 0x3abbdf8807bf1,
  0x1ed0361827bf3, 0x118c0ba817bf8, 0x5cbbdfc807bf9, 0x146c0b8017bfc, 0x136c0b6817c01,
  0x1e3be03007c06, 0x46bbe03807c07, 0x31bc0d5817c08, 0x1a5063d037c09, 0x1fd036d827c0b,
  0x386c0db817c0e, 0x34bc0da817c12, 0x326be09807c13, 0x289be0a807c15, 0x38bc0df817c17,
  0x336be0e007c1c, 0x32bbe0e807c1d, 0x3bbc0c8817c21, 0x1f50632837c25, 0x1d3c0cb017c26,
  0x5abbe14807c29, 0x2ebbe17007c2e, 0x29bbe18807c31, 0x41bbe19807c33, 0x61bbe1a807c35,
  0x1f3be1b007c36, 0x61be1c007c38, 0xb43e1c807c39, 0x9e43e1f807c3f, 0x74b3e20007c40,
  0xa60be24007c48, 0xa464212817c49, 0xde0c210817c4c, 0xdc0c20f017c4e, 0xc62be29807c53,
  0xc543e2d007c5a, 0x474be2f007c5e, 0x461be31807c63, 0x1aa41de017c68, 0x2a241dc817c6d,
  0x2a06ce037c6e, 0x2c7c1e6817c70, 0x89fc1e6017c71, 0xee13e39807c73, 0xb92be3a807c75,
  0x4d33e3b007c76, 0xba23e3b807c77, 0x8c0c1e1817c7b, 0x867c1e0017c7d, 0x5e24202017c82,
  0x4a23e41807c83, 0x75b3e43007c86, 0x9f9be43807c87, 0xa164206817c8a, 0x684be46007c8c,
  0x9f64209817c90, 0x1e9be49007c92, 0xee2be4a807c95, 0x8b806f5037c97, 0x60241f5017c9a,
  0x2b241f5817c9b, 0xbb9be51007ca2, 0xcee41f9817ca3, 0x749be52007ca4, 0xab23e53807ca7,
  0x4b9be55007caa, 0xb2c3e57807caf, 0x6a63e58807cb1, 0x6a33e5b007cb6, 0xd52be5c807cb9,
  0xac23e60807cc1, 0xac73e62807cc5, 0xd6b415b817cc7, 0xafe413e817cca, 0xdf1413e017ccb,
  0xc343e69007cd2, 0x66b3e6a007cd4, 0x33e3e6d007cda, 0xcb14139817cdf, 0x6233e71007ce2,
  0x91fc128817ce5, 0x277c133017ce6, 0xea2be73807ce7, 0xa793e76807ced, 0x93412e017cf0,
  0x82fc12d017cf2, 0x68002f2827cf5, 0x27b414d017cf9, 0x4b4be7d007cfa, 0xe543e7f807cff,
  0x78b3e80007d00, 0xacbbe84007d08, 0x561be85007d0a, 0xdfe414f817d0e, 0x8234141017d12,
  0xc263e8a007d14, 0xcbb3e8c807d19, 0x8263e91007d22, 0x302411d817d2a, 0x2623e96807d2d,
  0x6ab3e97007d2e, 0xb724124817d35, 0xa523e9c007d38]

theorem mhnbFullAnchorBatch78_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch78 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch78_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch78) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch78_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
