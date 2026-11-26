module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch55 : List Nat := [
  0xb54ab6a8056d5, 0xb442b6c0056d8, 0xba42b6c8056d9, 0xae12dc78156dc, 0x29b2dc70156dd,
  0x29f2dc50156e6, 0xae52dc58156e7, 0x500adb68156e9, 0x9fd2b758056eb, 0x86f2b770056ee,
  0xe452b788056f1, 0x8caab790056f2, 0x510adbc0156f4, 0xce52b7c8056f9, 0x2cf2b7f0056fe,
  0xbc52b7f8056ff, 0xa452dd9815700, 0xcd12de0815709, 0xbda2b8580570b, 0x1e29a2503570c,
  0xe312de381570f, 0x6f62b89005712, 0xc052b8a005714, 0x134adcc015718, 0xb342b90805721,
  0x8eaab91005722, 0x6bf1a12035723, 0x7acadd3015726, 0xc7217c2825727, 0x7a62b9580572b,
  0xc9eab9600572c, 0x97babb9815731, 0xeeab9a805735, 0x923abb381573b, 0x1db2bb601573d,
  0x76babb801573f, 0xbd31b4f835745, 0x1d4aba500574a, 0x766aba580574b, 0xe629b5882574f,
  0x976abd2015750, 0x78babd0815754, 0x776abab805757, 0xa5d1b56025758, 0x77babac805759,
  0xe3abca01575a, 0xee31b5e82575e, 0x786abaf80575f, 0xbd31b4f825763, 0x923abb3805767,
  0x1db2bb600576c, 0x76babb8005770, 0x97babb9805773, 0xeeab9a815777, 0x37b1b4302577a,
  0x8dbabc781577c, 0x8d6abc0805781, 0x8ebabc1805783, 0x8d6abc0815784, 0x8e6abc3805787,
  0x3719b4582578a, 0x8dbabc780578f, 0xee31b5e835790, 0x786abaf815791, 0xe3abca005794,
  0x92eabcc005798, 0x1d4aba5015799, 0x776abab81579c, 0xa5d1b5603579e, 0x77babac81579f,
  0x78babd08057a1, 0x9be1b690257a3, 0x976abd20057a4, 0xb8aac6f8157ad, 0xb7cac688157b0,
  0x9b31b790357b2, 0x50e2bda8057b5, 0x4c4abdb0057b6, 0x221abdd8057bb, 0x4caabdf0057be,
  0x7c21b9c8357c2, 0x2ff2be20057c4, 0x94aac850157c6, 0xdd7ac868157c9, 0xcc52be88057d1,
  0x12cabec0057d8, 0x947ac558157d9, 0x7921b0d8257df, 0x38cabf00057e0, 0x92fac4f8157e3,
  0x6bf9b710357e7, 0x8e8ac538157e8, 0x1232c4d0157ec, 0x71aac4e0157ee, 0xdfbac7a0157f0,
  0xf1b9b8d0357f1, 0xdb32c798157f3, 0xa569afc0257f4, 0xdbcac768157f8, 0x9b49b870357f9,
  0xb452c750157fe, 0xb352c758157ff, 0xba52c00805801, 0x551ac01805803, 0xdf6ac02005804,
  0xdc52c0500580a, 0xca82c5a81580f, 0xca52c0c005818, 0xf2ac5b01581a, 0x2e0ac11805823,
  0x30f2ce7015824, 0xddaace1815827, 0x300ac14805829, 0xffac1700582e, 0x2f0ac18005830,
  0xdc82cdc815833, 0x34ac1c005838, 0x9b99bb4825839, 0x30cac20005840, 0xb84acff815843,
  0xab82c23805847, 0xd482cf581584c, 0x4daac2700584e, 0x2ef2c2a005854, 0xad82c2a805855,
  0x3832c2c005858, 0x6d89be9035859, 0x7d1acca01585d]

theorem mhnbFullAnchorBatch55_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch55 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch55_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch55) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch55_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
