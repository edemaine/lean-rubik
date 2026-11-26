module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch17 : List Nat := [
  0x3dc8d69001ad2, 0x3444ac5831ad6, 0x6bc8d6e001adc, 0x9974ad3011ae2, 0xdbe4ad4011ae4,
  0xb3a8d73801ae7, 0x3444ac5811aea, 0x9274acf011aee, 0x69c8d7a001af4, 0xdbe4ad4031afb,
  0xb3a8d73821afd, 0xa8a8d7f801aff, 0x54a4ae9811b00, 0x9620d80801b01, 0x34f4afd031b04,
  0xdb6caef011b07, 0xb6e4af0011b08, 0xc700d85801b0b, 0xc800d88801b11, 0xc900d8a001b14,
  0xc018d8b001b16, 0x8440d8e001b1c, 0x8e40d8e801b1d, 0x8e40d8e821b20, 0x8440d8e021b21,
  0x8ef0d97021b25, 0x8ef0d97001b2e, 0xe40d98801b31, 0x3b48d99001b32, 0xddf4bb3811b37,
  0xb3e4bdf831b38, 0xa6d8da0001b40, 0xa114bae811b41, 0xa1f4bad011b42, 0x1f98d11021b43,
  0xca00da5801b4b, 0x79b0da8001b50, 0x6660daa001b54, 0x79a4be6831b55, 0x5a18dad801b5b,
  0xcb00daf801b5f, 0x2a7cb7a011b60, 0x2aa4b78811b65, 0x4c30db3001b66, 0xcc00db5801b6b,
  0xad28db6801b6d, 0x940cb7f011b6f, 0x950cb7e011b70, 0xbb38dba001b74, 0x960cb7c011b75,
  0x94c4b9d011b79, 0x2fa0dbe001b7c, 0xdd14ba4811b81, 0x7c74bc3031b8a, 0xcc38dc6801b8d,
  0x1818dc8001b90, 0x53c0dc9001b92, 0x76a4bcc831b9c, 0xaef0dd0801ba1, 0x5098dd1001ba2,
  0xc7e4bd4831ba7, 0x840dd4001ba8, 0x4e40dd5801bab, 0x6528dd6001bac, 0xa7d8dd8801bb1,
  0xdbbcb67031bb3, 0xd21cb73811bb6, 0xa5d8ddc001bb8, 0x7460ddd801bbb, 0xec14b70811bbc,
  0x7d60de0001bc0, 0x7260de0801bc1, 0xdb14b4a811bc7, 0xede4b49811bc8, 0xcd00de5801bcb,
  0xcdbcb50811bcf, 0xce00de8801bd1, 0xcf00dea001bd4, 0x43f0deb001bd6, 0x49a0dee801bdd,
  0xd000df0001be0, 0x490cb44811be5, 0x480cb3f011bee, 0x1918df8801bf1, 0x60c0df9001bf2,
  0xdbbcb67011bf7, 0xd100dfc001bf8, 0xa5d8ddc021bff, 0xd200e00801c01, 0xbf14b64811c02,
  0xe434b65811c05, 0xdf34b63811c06, 0x38a4b55811c0b, 0x2bc0e06801c0d, 0x94f4b57011c0e,
  0xdb14b4a831c10, 0x2b28e09001c12, 0x6918e0a001c14, 0xb90cb5a811c15, 0xccd0e0e801c1d,
  0xb80cb5f811c1f, 0x2488bbe821c21, 0x893c942011c22, 0xe68e11801c23, 0x9abc93d811c27,
  0x177493b011c2a, 0x27746e9031c2c, 0xd88e18001c30, 0xc88e18801c31, 0xe7ac6e0831c32,
  0x8b3c93a811c37, 0x548e1c001c38, 0x2a68e1c801c39, 0xae00be1821c42, 0x2b68e21801c43,
  0x446c956011c47, 0x436c957811c49, 0x2d68e26001c4c, 0x2c68e26801c4d, 0x11b8e27001c4e,
  0x1e30bd6021c50, 0x158c92a011c52, 0xeb8e2a001c54, 0x178c924011c59, 0x4938e2d801c5b,
  0x5f30e2f001c5e, 0x80b8e2f801c5f, 0x1570e31001c62]

theorem mhnbFullAnchorBatch17_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch17 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch17_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch17) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch17_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
