module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch79 : List Nat := [
  0xd7e4121017d3a, 0xd47c120017d3d, 0x6fb3ea1007d42, 0xe22bea1807d43, 0x185039c827d47,
  0x6cb3ea4007d48, 0x91b40f8017d4a, 0xaa23ea8807d51, 0xf18bea9007d52, 0xcf63eab007d56,
  0xb3bc0fd817d57, 0x1b23eac007d58, 0x45240ed017d5b, 0xc5ebeb1007d62, 0xc7ebeb1807d63,
  0x76505f0037d64, 0x79505ef837d66, 0x92b40f3017d67, 0x8e505ed837d6b, 0xcfebeb6007d6c,
  0x2423eb9007d72, 0x4f24110817d74, 0xb22bebc807d79, 0xeefbebd807d7b, 0xb16c11a817d7c,
  0xe41bebf807d7f, 0xf113ec1007d82, 0xb11bec3807d87, 0x1ba4104017d88, 0x5324104817d89,
  0x1fa4106017d8c, 0x18d05f4837d8f, 0x7f4c108017d90, 0xae2c108817d91, 0xb323ecb807d97,
  0x77505fc837d98, 0xa823ecc807d99, 0xc0bbece007d9c, 0xc9b3ecf007d9e, 0xd9bed0807da1,
  0x3e241d1017da3, 0xaa7c1da817da8, 0xa69bed5007daa, 0x6433ed6007dac, 0x9f141d6817db1,
  0xacc3edb807db7, 0x6563edc007db8, 0x7b63edc807db9, 0xa5bbede007dbc, 0xe643ee0807dc1,
  0x954c1ac017dc2, 0xc743ee1807dc3, 0x4a4bee3007dc6, 0xee63ee4807dc9, 0xb5141af817dcb,
  0x88b41b0017dcc, 0x77d03ee827dce, 0x4e23ee8807dd1, 0x3f23ee9007dd2, 0x4e33eeb007dd6,
  0xef13eed807ddb, 0xeeb3ef0807de1, 0x740c1a5017de2, 0xeea3ef2807de5, 0x4c241c4817dec,
  0x32c3ef6807ded, 0x73b3ef7007dee, 0x774bef8007df0, 0xab9bef8807df1, 0xbb141ce017df5,
  0xad1c1cf017df6, 0x321befd807dfb, 0xcc0c1c9817dfd, 0x141bf00007e00, 0x61241ba817e05,
  0x76341bb017e06, 0x79003f4827e07, 0xcc9bf05807e0b, 0x4a9bf06807e0d, 0xc6b3f0a007e14,
  0x3623f0e807e1d, 0xd77c19f017e1e, 0xa3c3f0f807e1f, 0x5b9bf12807e25, 0x9e7c19a017e28,
  0x9fb4198017e2d, 0xf013f19007e32, 0xe914179017e34, 0xbcbbf1c807e39, 0xe843f1d807e3b,
  0xc024178017e3e, 0xa9bbf1f807e3f, 0x62e3f21007e42, 0x6c63f21807e43, 0x4223f25007e4a,
  0x2c23f25807e4b, 0xa7c164017e4c, 0xb6bbf27807e4f, 0xb423f2b007e56, 0xb7c16a017e58,
  0x4b0c169017e5a, 0x4a0c169817e5b, 0x11c3f30807e61, 0x292418a817e63, 0x3723f32807e65,
  0xd063f34007e68, 0xbe9bf35007e6a, 0x5f98426827e6c, 0x5d9bf36807e6d, 0xe714191017e71,
  0xc6c3f3b007e76, 0x3480663837e79, 0x4323f3d807e7b, 0x1f23f3e007e7c, 0x5a2417e817e7d,
  0xa043f3f007e7e, 0xbb0c181017e82, 0xadc3f43007e86, 0xae23f44807e89, 0xb914185817e8b,
  0xba0c186817e8d, 0x7c0040a827e8f, 0x34001fb837e9b, 0x5b3f4e007e9c, 0x2cbbf68817e9e,
  0x116bf50807ea1, 0x42bbf62817ea7, 0x1c3bf54007ea8]

theorem mhnbFullAnchorBatch79_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch79 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch79_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch79) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch79_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
