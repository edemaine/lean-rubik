module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch57 : List Nat := [
  0x536ad0e805a1d, 0x2cb19f0025a1e, 0x4f6ad0f805a1f, 0x86b19ef025a20, 0x506ad12805a25,
  0x516ad14005a28, 0xdf2a3e015a2a, 0x526ad16005a2c, 0x73eaa61815a33, 0xef2a63015a36,
  0x796ad1c805a39, 0x213aa66015a3c, 0x7661728835a3d, 0x293ad22805a45, 0x7a6ad23805a47,
  0x7beaa5f015a4f, 0x283aa5d815a50, 0x2b3ad29805a53, 0x8f6ad2b805a57, 0x6e62a5a815a5c,
  0x5f4aa5b015a5e, 0x93ad32005a64, 0xaa11a00825a65, 0xd3aa3b015a66, 0x873ad34805a69,
  0x81bad37005a6e, 0x223ad39805a73, 0x233ad3a805a75, 0x18caafc015a7c, 0x4fcad40005a80,
  0x18a9998025a84, 0x4faad47005a8e, 0x132ad48005a90, 0x46caaf4015a93, 0x7aaad4d005a9a,
  0xc761762835a9b, 0x79cad4f005a9e, 0x6bb2af6015a9f, 0xb6caaf1815aa4, 0xb3199bb825aa7,
  0x184ad54005aa8, 0x50cad55005aaa, 0x76f1767035ab4, 0x53aad5d005aba, 0xaea2d5e805abd,
  0xc7b176e835abf, 0x76c9993025ac2, 0xe4bab13815ac6, 0xe2a2b13015ac7, 0xaa19757835ac9,
  0x8fcad67005ace, 0xa7e2d68005ad0, 0xa4e2d69805ad3, 0xb0e2d6a805ad5, 0xa2a2d6d005ada,
  0xa5a973d835ae1, 0xb8a2d71805ae3, 0x50299c5025ae4, 0x69b2aeb015ae7, 0x22f2d75005aea,
  0xb852d77805aef, 0x142aac0015af4, 0x7621788835af5, 0x4aaaacb015af6, 0x7a0ad7c805af9,
  0xccaaac5815b03, 0x297ad82805b05, 0x790ad83805b07, 0x182ad84005b08, 0x53cad85005b0a,
  0x76b177f035b0c, 0xc7f1786835b11, 0x50aad8d005b1a, 0xaee2d8e805b1d, 0x51cad91005b22,
  0xcaa2adb815b27, 0x51aad99005b32, 0xa552ace015b39, 0x4ee2acc815b3a, 0xa752d9d805b3b,
  0x7721795835b3d, 0x2bb2da0005b40, 0xd112da1005b42, 0xcc42ad1815b44, 0x77b1798035b48,
  0xa061a6d025b4a, 0x434aad3015b4e, 0xcda2da7805b4f, 0xa64aaaa815b51, 0x8172dab005b56,
  0x2f1aab1815b5b, 0xa97adaf805b5f, 0xa9b2db0805b61, 0xa8e2db2805b65, 0x9fd2b75815b6a,
  0x500adb6805b6d, 0x2cf2b7f015b6e, 0x4f0adb7805b6f, 0x530adba805b75, 0x510adbc005b78,
  0x8caab79015b7a, 0x520adbe005b7c, 0x86f2b77015b7e, 0x52cadc1005b82, 0xb442b6c015b83,
  0x29f2dc5005b8a, 0xae52dc5805b8b, 0x29b2dc7005b8e, 0xae12dc7805b8f, 0x52aadc9005b92,
  0xb54ab6a815b93, 0x134adcc005b98, 0xb342b90815ba1, 0x79aadd1005ba2, 0x6bf1a12025ba3,
  0x7acadd3005ba6, 0xc7217c2835ba7, 0x7a62b95815bab, 0xc9eab96015bac, 0xa452dd9805bb3,
  0xb052ddc805bb9, 0xc052b8a015bba, 0xbda2b85815bbc, 0xcd12de0805bc1, 0x1e29a25025bc5,
  0xe312de3805bc7, 0xa252de4805bc9, 0xd311a3a825bcb]

theorem mhnbFullAnchorBatch57_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch57 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch57_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch57) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch57_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
