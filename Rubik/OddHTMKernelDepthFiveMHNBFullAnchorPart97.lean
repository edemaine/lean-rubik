module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch97 : List Nat := [
  0x33115e019913, 0x79bcd77829916, 0xf1dcc8d00991a, 0x91e118801991b, 0xcf34c8e80991d,
  0x183cd8b02991f, 0xe244c91009922, 0x6ce4c92809925, 0x6fe4c9500992a, 0xaa74c9680992d,
  0xb3d118f81992f, 0xcf94c99809933, 0xf14cc9a009934, 0xed9cc9d00993a, 0xb17118681993c,
  0x5e19185019941, 0x874113581994c, 0x9bfcca8009950, 0x9cfcca8809951, 0x998ccab009956,
  0x9a8ccac809959, 0x3d3113a01995b, 0x9b0ce1282995e, 0x90b1128019967, 0x594912901996b,
  0x591913101996f, 0xd689132019970, 0x9944cbd00997a, 0xe80ccc1809983, 0x3e19125819984,
  0xdd1ccc3809987, 0x229912281998a, 0xddeccc780998f, 0x3da114e019991, 0x9b24cc9009992,
  0xb7c1157819996, 0xce34ccd80999b, 0xe8c4ccf80999f, 0xe874cd08099a1, 0xced4cd28099a5,
  0x9a44cd58099ab, 0x9c24cd68099ad, 0xa8691478199ae, 0x23991468199b2, 0xaa6914a8199b4,
  0xf34ccda8099b5, 0xe894cde8099bd, 0x16c4ce00099c0, 0x9a212268199c2, 0x8ba12250199c5,
  0x3c0cce38099c7, 0xe8d92298199c8, 0x2c4e840299cd, 0xbc3122e8199d0, 0xe0d922e0199d1,
  0xd77122a8199d2, 0x3d0cceb0099d6, 0xaa0cebe8299dc, 0xf32ccee8099dd, 0x99e12188199de,
  0x9c64cf28099e5, 0x9ae12218199e6, 0x9a1ccf58099eb, 0xe8d4cf68099ed, 0x6e7920d8199f4,
  0xf12ccfe0099fc, 0xedc4cff0099fe, 0x8909216019a01, 0xcfd4d01809a03, 0x17c4d04009a08,
  0x46a4d05809a0b, 0xd809246019a12, 0xb30cd09809a13, 0xcd99241819a14, 0x791ce96829a1b,
  0x5599242819a1c, 0x6fc1232019a22, 0x6cc4d11809a23, 0x5499236819a2a, 0xc0d923b019a2e,
  0xb0d9234819a32, 0x6c9cd19809a33, 0x1b311e8019a39, 0x767ce50029a3b, 0x797ce4f829a3c,
  0xc7d91ed819a40, 0x8e7ce4d829a41, 0xc5d91f1819a44, 0x6c0cd24809a49, 0x6b0cd27009a4e,
  0x467cd27809a4f, 0x53b11df019a51, 0x96e11dc819a56, 0xe89cd2d809a5b, 0xce74d2f809a5f,
  0xe834d30809a61, 0x9b64d31009a62, 0xce94d32809a65, 0x6fa4d35009a6a, 0x6ca4d36809a6d,
  0x18791d3019a6f, 0xb394e65829a71, 0xcf74d3a809a75, 0xe21cd3b009a76, 0xf184d3d009a7a,
  0x4311d6019a7b, 0xaa34d3e809a7d, 0x19c1200819a82, 0x18c1200019a83, 0xb2b1208819a92,
  0x189ce78029a93, 0x3448adb039a99, 0x3dc4d4d009a9a, 0x6bc4d4e009a9c, 0xb39cd50809aa1,
  0xa8991f8819aaa, 0xdbf4e56829aac, 0x93209f0819ab1, 0xa0cd59009ab2, 0xb0cd5c009ab8,
  0x73389f5819abb, 0xbdd1178839ac1, 0xe701179039ac2, 0xc0cd62809ac5, 0x13709fb019ac6,
  0x163cd64009ac8, 0x9becd65809acb, 0x18f09e9019acc]

theorem mhnbFullAnchorBatch97_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch97 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch97_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch97) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch97_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
