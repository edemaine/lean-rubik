module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch80 : List Nat := [
  0x44bbf54807ea9, 0x34d0214037eab, 0x1a3bf81017eae, 0x5fbbf58007eb0, 0x1fbbf59007eb2,
  0x43bbf59807eb3, 0x2abbf7e017eb7, 0x2bbbf7f817eb9, 0x60bbf79817ebc, 0x42bbf62807ec5,
  0x34001fb827ec7, 0x2dbbf66807ecd, 0x116bf50817ece, 0x2cbbf68807ed1, 0x376bf76817ed9,
  0x37bbf74817ede, 0x356bf6f807edf, 0x366bf74007ee8, 0x37bbf74807ee9, 0x376bf76807eed,
  0x60bbf79807ef3, 0x34d0214027ef8, 0x20bbf7d007efa, 0x44bbf54817efb, 0x2abbf7e007efc,
  0x2bbbf7f807eff, 0x1a3bf81007f02, 0x5ebbf82007f04, 0x1fbbf59017f06, 0x43bbf59817f07,
  0x2c81b0027f08, 0xe0ec01e017f0a, 0xd76401f017f0c, 0xa26bf87807f0f, 0x9a34018017f11,
  0xa0ebf89007f12, 0x4f4bf8b007f16, 0xa36bf8c007f18, 0x3c1bf8d807f1b, 0x8bb4015017f1c,
  0xc66bf92807f25, 0x8033f94007f28, 0x7ae3f96807f2d, 0xc56bf9b007f36, 0x5e7c006017f3a,
  0xb4bbf9e807f3d, 0x2d33f9f007f3e, 0x6cfc001817f3f, 0x17fc002017f45, 0xb623fa4007f48,
  0xe78bfa5007f4a, 0xda8bfa6807f4d, 0xedfc029817f53, 0xe06402b017f55, 0xed2c026817f58,
  0xad6bfad007f5a, 0xec2c024817f5c, 0xae6bfaf807f5f, 0x89b4023017f61, 0xadbbfb3007f66,
  0xaf6bfb3807f67, 0xf27c011817f6d, 0xdc8bfb7007f6e, 0xdd9bfb9807f73, 0x30e3fba807f75,
  0xa924010817f77, 0x6d3400e017f79, 0xd27bfbe807f7d, 0x580bfc0807f81, 0x10b3fc1007f82,
  0x15fbfc3007f86, 0x590bfc3807f87, 0x5a0bfc7807f8f, 0x5b0bfc8007f90, 0x5d0bfc8807f91,
  0x5c0bfca807f95, 0xc00bfcd807f9b, 0xbe0bfce807f9d, 0xac8177027f9e, 0xe00c0ae017fa0,
  0xc9940af017fa2, 0xaf240ac817fa4, 0xb5240ac017fa5, 0xbf0bfd7807faf, 0xe72bfd8807fb1,
  0x827c07f017fb4, 0xa48183027fb6, 0xda2bfdc807fb9, 0x7c7c07c017fbf, 0x1e0018a827fc5,
  0x894bfe7007fce, 0xaebbfe9807fd3, 0xafbc09c817fd4, 0xe09c09d017fd6, 0x5f002c1837fdd,
  0xecfbfef807fdf, 0x8963ff0807fe1, 0x82e4089017fe4, 0xa4fbff4007fe8, 0xde9bff4807fe9,
  0x7ce4080817feb, 0xa1fbff7007fee, 0x1f8019f827fef, 0x1e801a0827ff1, 0xb5bc083817ff3,
  0xcf7bffb007ff6, 0xe78bfa5017ff8, 0xda8bfa6817ffb, 0x627c001008002, 0x6cfc001808003,
  0x17fc002008004, 0x8f8c003808007, 0x5e7c00600800c, 0xb4bbf9e81800f, 0xdd9bfb9818011,
  0xdc8bfb7018014, 0xd23400c808019, 0x6d3400e00801c, 0x30e3fba81801e, 0xa924010808021,
  0xf27c011808023, 0x3c1bf8d818029, 0x8bb401500802a, 0xa0ebf8901802e, 0x9a34018008030,
  0xe8ec019808033, 0xb82401b808037, 0xbc2401c808039]

theorem mhnbFullAnchorBatch80_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch80 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch80_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch80) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch80_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
