module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch58 : List Nat := [
  0xaca2b66815bd0, 0x23f2de9005bd2, 0xa5a2b64015bd4, 0xa812dec805bd9, 0x87f2def005bde,
  0xe679a3e825bdf, 0x227adf1805be3, 0x9f3ab43015be6, 0x81fadf5005bea, 0x97adf6005bec,
  0xaa52b40815bed, 0x237adfa805bf5, 0x877adfb805bf7, 0xa212dfc805bf9, 0xa5e197c025bfc,
  0x87b2e00005c00, 0xe63ab36815c01, 0x23b2e03005c06, 0xa852e04805c09, 0xd352b2e815c0b,
  0x6762b2c015c0e, 0x8162b50815c11, 0x8132e0b005c16, 0xa93ae0d805c1b, 0xa952b57815c1f,
  0xa9f2e10805c21, 0xa8a2e12805c25, 0x22b2e15005c2a, 0x504ab45015c2c, 0xb812e18805c31,
  0xab3ab4e815c33, 0xb8e2e1b805c37, 0xa2e2e1d005c3a, 0xa5c968d835c3f, 0xd5a2b2b815c47,
  0x5b1ab29815c4b, 0x5b4ab27015c4f, 0xbaaaa8f815c5f, 0x5f29a81025c60, 0x8f0ae31805c63,
  0x2b7ae33805c67, 0xb152a88815c6c, 0x112aa87015c6e, 0xbde1aa7825c74, 0xe352e3c805c79,
  0x7f62a7e815c7e, 0xcd52e40805c81, 0xa412e41805c83, 0x1e4aa79015c85, 0xb012e43805c87,
  0xa511a9a025c89, 0xa022a9d015c8a, 0x732aa9e015c8c, 0xada2aa0015c90, 0xcde2e48805c91,
  0x77616f5835c95, 0xd152e4b005c96, 0x77f16f7035c98, 0x24f2aa5015c9a, 0xa712e4d805c9b,
  0x2bf2e4f005c9e, 0x67b2a90015ca3, 0x5c1aa99815ca8, 0xe152e55005caa, 0xe112e57005cae,
  0xac52a98015cb3, 0x5d4aa97015cb6, 0xa4a2e5d805cbb, 0x4eaaa77015cbe, 0xa70aa77815cbf,
  0x8faae61005cc2, 0xa7a2e64005cc8, 0x76aaa71015cca, 0xb0a2e66805ccd, 0xaa416cc835ccf,
  0x132e68005cd0, 0x180ae69805cd3, 0x9b3ae85015cd9, 0xfeae6d805cdb, 0x532e6e005cdc,
  0x190ae6f805cdf, 0x16eae71005ce2, 0x883ae88815ce4, 0x5732e87015ce7, 0x486ae77015ce9,
  0x486ae77005cee, 0x496ae7c805cf9, 0x496ae7c815cfd, 0x913ae80805d01, 0x95eae82005d04,
  0xfeae6d815d08, 0x9b3ae85005d0a, 0x16eae71015d0d, 0x5732e87005d0e, 0x883ae88805d11,
  0x532e6e015d13, 0x98eae8b005d16, 0x956ae9a015d19, 0x2ae2e98815d1a, 0x736ae8e805d1d,
  0x716ae8f005d1e, 0x726ae8f805d1f, 0x946ae9d015d25, 0x263ae94005d28, 0x441ae95005d2a,
  0x2a3ae9e015d2d, 0x2ae2e98805d31, 0x736ae8e815d33, 0x956ae9a005d34, 0x263ae94015d38,
  0x946ae9d005d3a, 0x2a3ae9e005d3c, 0x441ae95015d41, 0x966aea3005d46, 0x716ae8f015d47,
  0xa28aea7805d4f, 0x9232ea8005d50, 0xdba2f3f015d57, 0xa3eaeac005d58, 0x341aead805d5b,
  0xb3c95dc835d5e, 0xb752f2c815d64, 0xb96aeb2805d65, 0x94b2eb3005d66, 0xb86aeb4805d69,
  0x8fe2eb6805d6d, 0xeda2f31815d6e, 0x38e2eb9805d73]

theorem mhnbFullAnchorBatch58_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch58 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch58_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch58) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch58_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
