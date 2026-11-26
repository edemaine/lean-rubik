module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch90 : List Nat := [
  0xdf4c6fb808df7, 0xbf446fc808df9, 0xe5fc6ff008dfe, 0x7818bca818e00, 0x9c1c701808e03,
  0x2340b95818e0a, 0x598c707808e0f, 0xa888b9b818e16, 0x367c70c008e18, 0x4d28b99018e1a,
  0x538c70d808e1b, 0xa800b8d818e21, 0x23c8b8c018e23, 0xf31c714008e28, 0x9a2c715008e2a,
  0xaa00b90818e2c, 0xe8fc718808e31, 0x9c7471b008e36, 0x340bac018e38, 0x8ca471e808e3d,
  0x9bac71f008e3e, 0xce4c721808e43, 0x4d98bb2818e45, 0xab88bb3818e47, 0xea24726008e4c,
  0x59a4728808e51, 0xf27472c008e58, 0xa988ba5818e5c, 0x3048ba7018e66, 0xdd34733808e67,
  0x902c734008e68, 0x9cc4736808e6d, 0xd61c737808e6f, 0xeafc738008e70, 0xea9473a808e75,
  0xd6bca02028e78, 0x9cac73f008e7e, 0x1644740008e80, 0x448c742008e84, 0x348c743808e87,
  0xb938c4d018e89, 0x7c0ca50028e8a, 0x5a30c4c018e8b, 0xbb00c51818e8c, 0xae30eaa838e90,
  0x1f30ea6038e93, 0x528c74a008e94, 0x387c74b808e97, 0xb800c40818e9c, 0xed3c74e808e9d,
  0x94e0c3c818e9e, 0xdb3c750008ea0, 0xb73c750808ea1, 0xb900c47018ea5, 0xedf4753008ea6,
  0x38b0c43018eab, 0xcd94756808ead, 0x718c30018eb1, 0x9844759008eb2, 0x2288c33818eb6,
  0x1378c33018eb7, 0xc034760008ec0, 0xda3c760808ec1, 0xe924761008ec2, 0xa894762808ec5,
  0x1340c60018ecb, 0x7ac0c61818ecd, 0xb348ec3838ece, 0x7998c69818ed0, 0xb69c769008ed2,
  0x6be476a008ed4, 0x469c76a808ed5, 0xc734a60828edf, 0x78c0c55818ee0, 0x3148c55018ee1,
  0x6648c5a018eeb, 0xcbc4777808eef, 0xecf4778808ef1, 0xeb6477a008ef4, 0x628b58018ef8,
  0x25c477e808efd, 0xb48b5b018efe, 0x3e8c77f808eff, 0x3f8c782808f05, 0xa600b60018f08,
  0x628c786008f0c, 0x638c786808f0d, 0x9b1c788808f11, 0xf1d4789008f12, 0x6b7478a008f14,
  0xdb64a3b028f15, 0x95e0b4c818f17, 0xbe4478c008f18, 0x65c8b52018f1e, 0xe634790808f21,
  0x7e74791008f22, 0x881c791808f23, 0x3ba8b55018f26, 0x4744795808f2b, 0x462c799008f32,
  0xc61c79b008f36, 0xc54c79d808f3b, 0x56c47a1008f42, 0xe98b64818f43, 0xb49c7a5008f4a,
  0xc89c7a5808f4b, 0x51b0b68018f4c, 0xcec47a7808f4f, 0x429c7a9008f52, 0xbcc47ab808f57,
  0x4c47ac008f58, 0xcc47ac808f59, 0x63447ad808f5b, 0x3a28b79018f62, 0x7698b79818f63,
  0xee0c7b4808f69, 0xa700b74818f6c, 0xaa4c7b7808f6f, 0x3f0faa018f70, 0xd7b1021838f75,
  0x696c7bd808f7b, 0x403c7be808f7d, 0x4c38faf018f7f, 0x6a6c7c2008f84, 0xa574838028f85,
  0x443c7c4808f89, 0x1270f8d018f8c, 0x9438f85818f90]

theorem mhnbFullAnchorBatch90_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch90 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch90_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch90) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch90_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
