module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch77 : List Nat := [
  0x337bcf50079ea, 0x317bcf68079ed, 0x2e84418279f3, 0x4b8bcfb0079f6, 0x564bcfd0079fa,
  0xdfb3d238179fd, 0x27e3d290179fe, 0xe52bcff8079ff, 0x78e3d02807a05, 0xacd3d04007a08,
  0x4b1bd05007a0a, 0x2e8441837a11, 0x4b8bcfb017a14, 0x337bcf5017a16, 0xeccbd0c807a19,
  0x317bcf6817a1c, 0xbf33d12807a25, 0xbf93d13807a27, 0x851bd14007a28, 0x8400461827a33,
  0x8468463827a37, 0x851bd14017a3c, 0x4b1bd05017a44, 0xdfb3d23807a47, 0xaf7bd24807a49,
  0xacd3d04017a4e, 0x78e3d02817a50, 0x27e3d29007a52, 0x9ce3d29807a53, 0xafbd2c007a58,
  0x4623cce817a59, 0x157bd2f007a5e, 0xb98bcd5817a63, 0x388bd33807a67, 0x468bd34807a69,
  0x377bd36807a6d, 0xedcbd39807a73, 0xf11bd3a007a74, 0xcffbd3d007a7a, 0xb123cc8817a7c,
  0x5e4bcc1017a85, 0x3823ce6817a8d, 0xad8bce8017a90, 0x7c804f9827a91, 0x2ee3cea017a94,
  0xb923d4a807a95, 0xbb1bd4f007a9e, 0x6d80501827a9f, 0x5623d52007aa4, 0xdf1bd53807aa7,
  0xbf2bd54807aa9, 0x9c4bd57007aae, 0x784bcdc017ab0, 0x8b0051b027ab2, 0xe593d59807ab3,
  0x3c23d5d007aba, 0x69bcb4017abc, 0x8a5051c827abf, 0xdab3d60807ac1, 0x2e4bcbb017ac7,
  0xe993d65007aca, 0x2b052e027ad0, 0x1ab0546037ad1, 0x2c50548837ad2, 0x4023d6a007ad4,
  0xee3bd85817ad8, 0x4d8bd6c807ad9, 0x328bd6d807adb, 0x11b3d6f007ade, 0xb91bd8b017adf,
  0x8650542837ae4, 0xba33d87817ae6, 0xe59bd77817ae8, 0x8ed0553827aeb, 0xe59bd77807aef,
  0x8e00551827af2, 0x374bd7b007af6, 0xe533d7e017af8, 0x37e3d7d807afb, 0xe533d7e007afc,
  0x1ab0546027b00, 0x2b052e037b01, 0x4d23d81807b03, 0x2c50548827b05, 0x328bd6d817b08,
  0x4d8bd6c817b0a, 0xee3bd85807b0b, 0xba33d87807b0f, 0x8650542827b11, 0xb91bd8b007b16,
  0x11b3d6f017b17, 0x111bd98817b1a, 0x3223d8e807b1d, 0xb17bda3817b1e, 0xb9b3d9d017b25,
  0xee83d94807b29, 0x5f1853d827b2a, 0x111bd98807b31, 0x3223d8e817b33, 0xba9bd9c807b39,
  0xb9b3d9d007b3a, 0x5f1853d837b41, 0xb17bda3807b47, 0x3c8bda7807b4f, 0x518bdac007b58,
  0xf24bdb1807b63, 0xed63db2807b65, 0x2484bc037b66, 0xe043db4007b68, 0xd7fbdb5007b6a,
  0xf1b3c86817b6b, 0x5ee3db6007b6c, 0xbb23c8b817b6d, 0x971bc8a817b6f, 0xe0fbdba007b74,
  0x8680595827b75, 0xa43c78817b79, 0xe71bdbf007b7e, 0x633c7e017b84, 0x7c50584027b87,
  0x1e0bc80817b89, 0xda1bdc7807b8f, 0x4b23c9d817b91, 0x33c3c9e817b94, 0x274bca3017b96,
  0xbf9bdcc807b99, 0x56e3dce007b9c, 0xec63dd0807ba1]

theorem mhnbFullAnchorBatch77_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch77 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch77_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch77) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch77_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
