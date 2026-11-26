module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch99 : List Nat := [
  0xddbce38809c71, 0xe11ce3b009c76, 0xaa6914a839c77, 0x96a4e3c809c79, 0x5344e3d009c7a,
  0x53f4e3f009c7e, 0x9b24cc9029c83, 0x4c98a4a819c89, 0x2228a49019c8a, 0xce84e46809c8d,
  0x4530ae1019c92, 0x92a0ae1819c93, 0x920ce4d009c9a, 0x8e7ce4d809c9b, 0x3ae4e4e009c9c,
  0x797ce4f809c9f, 0x767ce50009ca0, 0x459ce51009ca2, 0x8f7ce53809ca7, 0x9964e54809ca9,
  0xdbf4e56809cad, 0xb39cd50829cb3, 0x3448adb019cb4, 0x9260ada819cb7, 0xb7f4e5c809cb9,
  0x91a4e60009cc0, 0xf184d3d029cc1, 0xaa34d3e829cc4, 0x1830acc019cc8, 0xb394e65809ccb,
  0x13b0acf019cce, 0x75f8ad0819cd1, 0xc93ce69809cd3, 0x9108ad2019cd4, 0x9b64d31029cd9,
  0x72c4e6e009cdc, 0xa21ce6f009cde, 0xb79ce70809ce1, 0x3de4e72009ce4, 0xc83ce76809ced,
  0xb8c4e77809cef, 0x189ce78009cf0, 0x199ce78809cf1, 0x18c1200039d00, 0xb2f4e80809d01,
  0x2c4e84009d08, 0x1ac4e85009d0a, 0x250ce85809d0b, 0x220ce87809d0f, 0x3c28b21019d12,
  0xd77122a839d14, 0x260ce8c009d18, 0x240ce8d809d1b, 0x270ce8e009d1c, 0x230ce8f809d1f,
  0x9464e90809d21, 0xc144e94009d28, 0xb30cd09829d29, 0x791ce96809d2d, 0xbe84e97009d2e,
  0xa180b1b819d33, 0x47f4e9b009d36, 0x97a4e9c809d39, 0x5e44e9d009d3a, 0x2ac0b06819d3d,
  0xbb84ea2809d45, 0xb134ea6809d4d, 0x54c4eaa809d55, 0xc084eac009d58, 0x6f9ceae009d5c,
  0xa4d8b2c819d5d, 0xa480b33819d66, 0xb084eb3809d67, 0x3c4eb4009d68, 0x23c4eb6809d6d,
  0xa80ceb9809d73, 0x9f80b3c819d75, 0xa90cebb809d77, 0xf32ccee829d7c, 0xaa0cebe809d7d]

theorem mhnbFullAnchorBatch99_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch99 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch99_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch99) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch99_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
