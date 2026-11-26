module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch29 : List Nat := [
  0xa511a9a012de4, 0xcc19a9b812de7, 0xa022a9d022de9, 0x77616f5802deb, 0xc3216f6002dec,
  0x77f16f7002dee, 0xa6c96f9802df3, 0xdc96fb002df6, 0x3e71a01012dfa, 0x64616fe002dfc,
  0xaa11a00812dfd, 0x9f799fc012e05, 0xaca9703802e07, 0xb1119df812e09, 0x5f4aa5b022e0a,
  0xb9e19d5812e10, 0x11499d7012e1a, 0xeee970e802e1d, 0x327170f002e1e, 0xbb19c9012e23,
  0x18ead06832e25, 0x6371715002e2a, 0x75899d1812e2b, 0x188ad02832e2d, 0x6331717002e2e,
  0xcb19cf012e2f, 0x7f899cd812e33, 0x514971d002e3a, 0x506ad12832e3c, 0xd34171f802e3f,
  0xc861720802e41, 0xe4119f7812e47, 0x9f919f5812e48, 0xbc119f0812e4a, 0x2cb19f0012e4b,
  0x86b19ef012e4f, 0x14499e0012e50, 0x7661728802e51, 0x796ad1c832e57, 0x4ac99e4012e58,
  0xccc99e7812e5f, 0xc5b1732002e64, 0x6171733002e66, 0x2641735802e6b, 0x4ca19bc812e6d,
  0xab799c6812e70, 0x50299c5012e72, 0xc8899c4812e75, 0xa5a973d802e7b, 0x26a973f002e7e,
  0xb2e19a2812e82, 0x18a9998012e8a, 0x18caafc022e8e, 0x19a999b012e92, 0x4a974c002e98,
  0x3a4198d012e9b, 0xca974f002e9e, 0x6329751002ea2, 0x76c9993012ea7, 0xa769990812eac,
  0xee59756802ead, 0xaa19757802eaf, 0x7a219b1812eb0, 0x63a175a802eb5, 0x6bb2af6022eb6,
  0x8ec99b7012eb7, 0xc9899ba012ebd, 0xb3199bb812ebf, 0xc561762002ec4, 0xc761762802ec5,
  0x76f1767002ece, 0x70c99aa012ed4, 0x77c99ab012ed6, 0x1f299ad012eda, 0xc7b176e802edd,
  0xc8b176f802edf, 0x8121a70812ee5, 0x70b1774002ee8, 0x2f99776802eed, 0x2f49777002eee,
  0xa911a75812ef3, 0xa61977b002ef6, 0x1f4aab5022efa, 0x9e61a55012efc, 0x76b177f002efe,
  0xc8f1780802f01, 0x95c9a4c012f02, 0xc7f1786802f0d, 0x2179a42012f10, 0x7621788802f11,
  0x790ad83832f17, 0x613178c002f18, 0x7389a49812f1b, 0xc5f1792002f24, 0xeb1a43012f26,
  0x419794002f28, 0x24b1a65012f29, 0x7721795802f2b, 0xa552ace022f2c, 0x77b1798002f30,
  0x7349a6a012f33, 0xade1a6f012f36, 0xccf179b802f37, 0xa061a6d012f39, 0x32e179d802f3b,
  0xc36179e002f3c, 0x51c17a1002f42, 0xcae1a5b812f47, 0x51997a9002f52, 0xd197ac802f59,
  0x6721a34012f5c, 0xa5417b0002f60, 0xac417b0802f61, 0xc819a3b812f66, 0xd311a3a812f69,
  0x70617b5802f6b, 0xa5a2b64022f6e, 0x46a9a1b012f70, 0xb6a9a19812f75, 0x6bf1a12012f76,
  0x8eaab91022f77, 0xb342b90822f7b, 0x63e17be802f7d, 0xc5217c2002f84, 0xc7217c2802f85,
  0x2541a05812f8a, 0x2cf2b7f022f8b, 0xd3197c7802f8f]

theorem mhnbFullAnchorBatch29_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch29 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch29_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch29) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch29_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
