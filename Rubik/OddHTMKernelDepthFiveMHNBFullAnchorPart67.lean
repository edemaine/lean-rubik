module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch67 : List Nat := [
  0xbaf3517806a2f, 0xa0f3519006a32, 0xbc1b51b806a37, 0x7db351c006a38, 0x8e2351d806a3b,
  0x924243c816a3c, 0xc712378836a41, 0xcceb521806a43, 0x80b3523006a46, 0xd03b525806a4b,
  0xad3a441016a4c, 0x24a2431016a52, 0x7342432016a54, 0x2ba352a806a55, 0xa57b4f2026a56,
  0x7732383036a58, 0xcdb352c806a59, 0xadf2436816a5d, 0xa77b52f006a5e, 0x77a237e836a60,
  0xa072439016a62, 0xd13b531806a63, 0x8da240e816a69, 0x90aa40c016a6c, 0x8df2417016a6e,
  0xd523538806a71, 0xd512414016a74, 0xe512412816a79, 0xe57a410016a7d, 0xd5ab53f806a7f,
  0xf05b541006a82, 0xe273541806a83, 0x8873545006a8a, 0xcbca3ef816a8c, 0x42f3549006a92,
  0xcb6354b806a97, 0x424354d006a9a, 0x88c354e806a9d, 0x86ab54f006a9e, 0xd4ab54f806a9f,
  0xc463552806aa5, 0x6a4a3e2016aa8, 0x332a3e1016aaa, 0x8623558826aad, 0x8623558806ab1,
  0x60a3559006ab2, 0xd42355b806ab7, 0xd16355c006ab8, 0xea12409816ac0, 0x86ab54f026ac1,
  0xf0fb561006ac2, 0xe2c3563006ac6, 0x31423f5016aca, 0x8423566006acc, 0xcbeb568806ad1,
  0xc41b56b006ad6, 0x602b56d006ada, 0xd14b56d806adb, 0x103a1e1016ae0, 0x198b575806aeb,
  0x19eb577806aef, 0x108b57a006af4, 0x55ea1f5816af9, 0x123a1f3016afc, 0x5fcb580006b00,
  0x806b580806b01, 0x5cea1f8816b04, 0x28e21f6816b06, 0x613b584806b09, 0xe779f99036b0b,
  0x5c3b587806b0f, 0x1aea1c9816b11, 0x606b58a806b15, 0x1cea1c6016b1d, 0x5f6b58f006b1e,
  0x1f6a1c7816b20, 0x5e6b591806b23, 0x8bbb595806b2b, 0x603b596806b2d, 0x57b3598006b30,
  0x86bb599006b32, 0x57ea1e8016b35, 0x573b59b006b36, 0x60ea1e5816b3b, 0x42ea1e6816b3e,
  0x8beb5a1806b43, 0x281a1d5816b45, 0xd721ce016b46, 0x4eea1ce816b47, 0x6819f7a036b4a,
  0x61ea1d3816b4c, 0x1ec9f75036b4d, 0x6fbb5a8006b50, 0x9a6b5aa806b55, 0x553b5ab806b57,
  0x54aa297016b5c, 0xb0ea297816b5d, 0xa48b5b0806b61, 0xc0ea292816b64, 0x6fca292016b65,
  0xa4eb5b7806b6f, 0xbf7a2a8816b72, 0xdf622a7816b75, 0x194b5bb006b76, 0xdbd22ad816b77,
  0xa58b2e4026b7b, 0xd16b5be806b7d, 0xe4622ab816b81, 0x60ab5c1006b82, 0xd26b5c2806b85,
  0xe77227e016b8a, 0xe791fd1036b8c, 0xa42b5c7806b8f, 0x5cf35c9006b92, 0x80cb5cb006b96,
  0xc9ca27b816b98, 0x5eab5cd006b9a, 0xc16b5cd806b9b, 0x8b335d1006ba2, 0xe16b5d1806ba3,
  0xe2d22a0016ba7, 0xd4bb5d5006baa, 0xdaca29c816bac, 0xe26b5d8006bb0, 0x8bca299016bb2,
  0xde8b5db806bb7, 0xbdaa28b816bb9, 0x7baa282016bbe]

theorem mhnbFullAnchorBatch67_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch67 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch67_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch67) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch67_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
