module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch19 : List Nat := [
  0xb6b0efc001df8, 0x99a8efd001dfa, 0xdb00efd801dfb, 0x12b0f01001e02, 0x7af8f05801e0b,
  0x8078f07801e0f, 0x4518f09001e12, 0xa3b8f0e001e1c, 0xb5d8f0e801e1d, 0x4fb0f0f001e1e,
  0xb8d8f10801e21, 0xbff4a48811e24, 0xbef4a48011e25, 0xbcd8f16801e2d, 0xafd8f17801e2f,
  0xdc00f18801e31, 0x817ca1b011e34, 0x547ca14811e38, 0xdd00f1c801e39, 0x2030f1e001e3c,
  0xbcf0f20801e41, 0xa470f23001e46, 0xde00f23801e47, 0xdfd4a3e011e48, 0xa500b54021e4c,
  0xf1d4789031e4e, 0x9b1c788831e51, 0xdb64a3b011e52, 0xb33ca3b811e53, 0xdb9ca38011e55,
  0x5548f2b001e56, 0xb43ca35811e5b, 0xdf00f2e001e5c, 0xba38f2e801e5d, 0xe4d4a27811e61,
  0xe2f4a1e811e67, 0xaa4c7b7831e69, 0xa4b0f37001e6e, 0xa7b0f38001e70, 0xb0b0f38801e71,
  0x7698b79821e72, 0x8f98f39801e73, 0xd7d49b9811e79, 0xe0d49ba011e7a, 0x7128f3e001e7c,
  0xf1a466c031e7f, 0x8ff8f40801e81, 0x8688f43001e86, 0x7b78f44001e88, 0x8cf8f44801e89,
  0x240c6c021e8b, 0x5ff0f47001e8e, 0xe04c9b2811e8f, 0xb6d8f49801e93, 0xd84c9cb811e95,
  0x8f70f4d001e9a, 0xe72467e031e9c, 0x7a18f4e801e9d, 0xe7fc9c9011ea5, 0x5df0f53001ea6,
  0x899c9c8811ea7, 0x540c9a3811ead, 0x570c99d011eae, 0x550c99d811eaf, 0xc9b8f5a801eb5,
  0xb530f5c001eb8, 0xac4650831eba, 0xe000f5e001ebc, 0xaf30f5e801ebd, 0x8b9c9c5011ec2,
  0xd4d0f61801ec3, 0xe2bc9c4011ec7, 0xe100f65001eca, 0xda9c9c0811ecc, 0xe200f68001ed0,
  0x8b60f69001ed2, 0xded8f6b801ed7, 0xb04c9af811ed9, 0xdcd0f6d001eda, 0x6f2c9a6011ede,
  0xe300f71801ee3, 0xbd0c9ac811ee7, 0xe400f74801ee9, 0x98f49a7011eea, 0xe408f76801eed,
  0x7eec7d2811ef1, 0x3b3c7d0811ef5, 0x76f8ff8021efb, 0xe88f7e801efd, 0x6bec7d7011eff,
  0xbd7484d831f05, 0x4838f85001f0a, 0x9438f85801f0b, 0x92b8f87801f0f, 0x8ee8f89801f13,
  0x71c8f8a001f14, 0x7964845831f17, 0x6bbc7cb011f18, 0x1270f8d001f1a, 0x443c7c4811f1f,
  0x3f447e9811f23, 0x3e6c7eb811f27, 0xfb8f95001f2a, 0x406c7ee011f2c, 0x2f68f98001f30,
  0x2e68f99801f33, 0x3068f9b801f37, 0x7d40f9e001f3c, 0x41e47e5811f40, 0x449c7e5011f41,
  0x7138fa2001f44, 0x7cec7e1011f45, 0x6dec7e3011f4e, 0x433c7e3811f4f, 0xd7b1021821f51,
  0x3f0faa001f54, 0xa574838031f58, 0x8d38fac801f59, 0x4c38faf001f5e, 0x4d38fb0801f61,
  0x7238fb1801f63, 0x2240fb5801f6b, 0x50a0fb6801f6d, 0x4cc8fb8001f70, 0x4c28fb9001f72,
  0xceec88c811f75, 0x9b74881031f76, 0x96f4887011f7e]

theorem mhnbFullAnchorBatch19_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch19 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch19_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch19) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch19_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
