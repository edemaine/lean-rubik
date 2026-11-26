module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch68 : List Nat := [
  0xb5ca281816bc0, 0xb38b313826bc3, 0xc7ba288816bc7, 0xbd7b5e4806bc9, 0x55f35e7006bce,
  0xe0aa30d816bd1, 0x5e0b5e9806bd3, 0xaf9230f816bd5, 0x5f0b5ed006bda, 0x600b5ee806bdd,
  0x1f0b2a5826be0, 0x5ecb5f5006bea, 0xc10b5f5806beb, 0xa44b5f7806bef, 0x80ab5f9006bf2,
  0xe7d2029036bf4, 0x5cb35fb006bf6, 0xb6ea323016bf8, 0xe7332b6026bfa, 0x102b600006c00,
  0xd2ab605806c0b, 0xd2cb607806c0f, 0xf06360e006c1c, 0xdad2318816c1e, 0xde23610806c21,
  0xde42314816c24, 0xdabb616806c2d, 0xda33617806c2f, 0xe0b3619806c33, 0xb64a2fa816c37,
  0xd3722f9816c38, 0xa07b2d4026c3c, 0xc0b3620006c40, 0x8b2b621006c42, 0xe07b622006c44,
  0x9aab623006c46, 0xe49a2fd816c47, 0xbeaa21d816c49, 0xe73a001036c4b, 0x5daa21f016c4c,
  0x5c7b628806c51, 0x11ca217016c52, 0xc6ca21a816c54, 0x617b62c806c59, 0x5fab62f006c5e,
  0x800b62f806c5f, 0xae7a015836c62, 0xb542230016c63, 0x61f3635006c6a, 0xba4a237816c6b,
  0x61b3637006c6e, 0x7b1a232016c6f, 0xae3a017836c72, 0xb44a22e816c73, 0x60cb63d006c7a,
  0xd10b63e806c7d, 0x192b63f006c7e, 0xdb9339d826c7f, 0x651a202016c85, 0xa5ea204016c87,
  0x4e4a203016c89, 0x84a1fc016c8a, 0xd20b646806c8d, 0x60b3649006c92, 0xd17364a806c95,
  0x863364b006c96, 0xd43364b806c97, 0xe2cb64e806c9d, 0xd49a223816ca0, 0xf0d3651006ca2,
  0x869a220816ca5, 0x63aa213016ca8, 0x1e1a00d036cac, 0xbdb3659806cb3, 0xef42210816cb7,
  0x6f7365d006cba, 0xc07b65e006cbc, 0xcc7220d816cbf, 0xa1722d3016cc4, 0x1ea9f4d036cc5,
  0x9f722cd016cc6, 0xe4f22cd816cc7, 0x557b664806cc9, 0x5e322ce016ccd, 0x6841f46036cce,
  0x6ffb668006cd0, 0x8b8b669806cd3, 0x9a0b66a806cd5, 0xa43a2e5016cd8, 0x6f3366d006cda,
  0xcd7a2ea816ce1, 0xe3622eb816ce3, 0x1e41f5d036ce4, 0xbdf3673806ce7, 0xc03b676006cec,
  0x8b4b679006cf2, 0xa03a2bb016cf4, 0xc9422b5816cf7, 0x9acb67c006cf8, 0xe4c337f826cf9,
  0xc0f3680006d00, 0xe0f3681806d03, 0xe03b682006d04, 0xd333381826d06, 0xbdea2de816d09,
  0xbaea2dc816d0e, 0x55b3688006d10, 0xc7fb368826d13, 0xb3ea2d9816d17, 0xbd3b68c806d19,
  0xb4ea2d6816d1e, 0xe13b691806d23, 0x5d1a2c5816d25, 0x67e22bc016d2a, 0x5c4a2c3016d2d,
  0xac3a2c4016d2e, 0xe17b699806d33, 0xec7225a816d3b, 0xbfaa25b816d3d, 0xafca254816d40,
  0x577b6a1006d42, 0x607b6a2806d45, 0x86fb6a3006d46, 0x8bfb6a5806d4b, 0x57f36a7006d4e,
  0xf0936a9006d52, 0xe2ab6aa806d55, 0x86736ab006d56]

theorem mhnbFullAnchorBatch68_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch68 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch68_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch68) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch68_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
