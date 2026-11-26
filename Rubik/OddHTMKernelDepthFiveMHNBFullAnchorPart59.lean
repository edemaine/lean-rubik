module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch59 : List Nat := [
  0xcdfaf30815d75, 0xdb52f2e815d76, 0x2232ebd005d7a, 0x76895d2835d7c, 0x17b2f1f015d7f,
  0x5532ec3005d86, 0xb5a2ec4005d88, 0x99faf22815d8a, 0x177af22015d8b, 0x7cfaf24015d8d,
  0x79f1607035d98, 0xca42ecd005d9a, 0x6632ece005d9c, 0x79e2ece805d9d, 0x5a4aecf005d9e,
  0xcb6aed3805da7, 0x3eb2f41015da9, 0xcd32f4b815db7, 0xdd52edc805db9, 0x949aedd005dba,
  0x7c32f43015dbf, 0x3a7aee0805dc1, 0xb32ee1005dc2, 0x18f960b025dc6, 0x3d7aee3805dc7,
  0xae1962b835dce, 0x697aee8005dd0, 0xc092f02015dd1, 0xc9a2efe815dd2, 0x1fb1626035dd3,
  0x7779612825dd5, 0x6b7aeeb005dd6, 0x8e4aef0015ddd, 0x8e4aef0005de0, 0x844aef2005de4,
  0x8ee2ef2805de5, 0x8ee2ef2815dee, 0x844aef2015def, 0x3a7aee0815df0, 0xb32ee1015df5,
  0x3d7aee3815df6, 0x18f960b035df7, 0x1fb1626025dfc, 0xc9a2efe805dfd, 0xb332eff805dff,
  0x7779612835e00, 0xc092f02005e04, 0xa832f02805e05, 0xae1962b825e07, 0x76e2f04805e09,
  0x959af10015e0b, 0x9e32f11015e0c, 0xc8a2f08805e11, 0xc7a2f0c805e19, 0x1f19635025e1a,
  0x959af10005e20, 0x9e32f11005e22, 0x76e2f04815e24, 0xc7a2f0c815e29, 0xaeb1640825e31,
  0x969af19005e32, 0x76895d2825e3b, 0x3e7af1e805e3d, 0x17b2f1f005e3e, 0x177af22005e44,
  0x99faf22805e45, 0x7cfaf24005e48, 0xb5a2ec4015e4d, 0x5532ec3015e4f, 0x94b2eb3015e51,
  0xb86aeb4815e54, 0xb96aeb2815e58, 0xb752f2c805e59, 0xdb52f2e805e5d, 0x38e2eb9815e5e,
  0xcdfaf30805e61, 0xeda2f31805e63, 0xed52f33005e66, 0x9932f37005e6e, 0x9232ea8015e73,
  0x341aead815e74, 0xb3c95dc825e77, 0xb7a2f3e805e7d, 0xdba2f3f005e7e, 0x3eb2f41005e82,
  0x7c32f43005e86, 0x949aedd015e89, 0xdd52edc815e92, 0xcd32f4b805e97, 0x5a4aecf015e9f,
  0x79e2ece815ea2, 0x6632ece015ea3, 0xd952f53805ea7, 0x79f1607025eab, 0xca42ecd015eac,
  0x450af58805eb1, 0x12faf5b005eb6, 0x470af60805ec1, 0x460af62805ec5, 0xdf72fa3815ec8,
  0xdbfafa5015ecb, 0xa581544025ecc, 0xd242f69805ed3, 0xbf52fab815ed4, 0xb252f6b805ed7,
  0x521af6d005eda, 0xeb52f6e005edc, 0xec52f6f805edf, 0x3c32f71005ee2, 0x8a7af97015ee7,
  0x397af9d815eec, 0x6d7af9f015eef, 0xe9a2f79005ef2, 0xdaa2f7b805ef7, 0x929af7c805ef9,
  0x34b2f7d005efa, 0xa352f7e005efc, 0x54e2fcd815f00, 0xb70af80805f01, 0xdb0afc9015f05,
  0x544af83005f06, 0xb6a2fcc015f0b, 0xb60af87005f0e, 0x9ed2f8a005f14, 0xa152f8a805f15,
  0xddb2f8c805f19, 0xbe52fc2015f1d, 0xa1b2f8f005f1e]

theorem mhnbFullAnchorBatch59_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch59 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch59_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch59) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch59_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
