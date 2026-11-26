module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch38 : List Nat := [
  0x42fba26813c3d, 0x2cfba28813c41, 0x1591e24803c49, 0x5859e27003c4e, 0x5959e27803c4f,
  0x5a59e29803c53, 0x5b59e2c003c58, 0x5c59e2c803c59, 0x1091e2d003c5a, 0x5d59e2e803c5d,
  0xa11e30003c60, 0x4b59e31803c63, 0x4273a59013c6a, 0xb473a59813c6b, 0xb11e36003c6c,
  0x4a59e37803c6f, 0x2c73a55013c72, 0xb6d3a53813c77, 0x1c59e3e003c7c, 0x1d59e3e803c7d,
  0xaa9e3f003c7e, 0xbf6ba00813c81, 0xbe6ba02813c85, 0x1b59e43003c86, 0xc06ba05813c8b,
  0x1a59e47003c8e, 0x16a9e48003c90, 0xd7239f4013c92, 0x3d59e4a803c95, 0x3c59e4b803c97,
  0x2a9e54023c98, 0xe88b9f7813c9d, 0xbc639f8813ca0, 0x9a739fb013ca2, 0xe08b9fa013ca5,
  0x8bf39f9013ca6, 0x2a9e54003ca8, 0x3c439e5813cab, 0x2259e57803caf, 0x2559e59003cb2,
  0xd7239f4033cb4, 0x2459e5b003cb6, 0x2659e5c003cb8, 0x1aa9e5d003cba, 0x2759e5e003cbc,
  0x2359e5f803cbf, 0xaa9e3f023cc0, 0x5759e61803cc3, 0x5659e65003cca, 0xb563a10013ccb,
  0xc9d3a0c013ccc, 0x5559e67803ccf, 0xe06ba12013cd2, 0x5459e6b803cd7, 0x4859e6c803cd9,
  0x49f3a1f013cde, 0xd06ba1a813ce9, 0x4959e76803ced, 0x8923ab0813cf1, 0x1dd9e79803cf3,
  0x1bd9e7c003cf8, 0xa1bbab5013cfa, 0x1fd9e7d803cfb, 0x6e1e7e003cfc, 0x7ca3a80833cff,
  0x1ed9e80803d01, 0xa4bbabb013d06, 0x20d9e83803d07, 0x1291e84803d09, 0x4559e87003d0e,
  0x4659e8c803d19, 0x4759e8e803d1d, 0x1a7ba99013d22, 0x2afba9a013d24, 0x1ffba63033d28,
  0x3891e94803d29, 0x2bfba9d813d2b, 0x3191e97003d2e, 0x3859e97803d2f, 0x60fbaa1813d33,
  0x5efbaa2013d34, 0x3491e9b003d36, 0x30a3abe813d3c, 0xddc3ac3813d3f, 0x3059ea0803d41,
  0x2e59ea1003d42, 0xdcc3abf013d46, 0x2f59ea4003d48, 0xf91ea5803d4b, 0x2ca3aca813d51,
  0x8cc3ac9813d52, 0x86a3ac8813d55, 0x4f59eab803d57, 0x5359eac003d58, 0x5159eb0003d60,
  0x9fbbacd013d62, 0x5259eb2003d64, 0x5059eb3003d66, 0x1cd9eb6003d6c, 0x892baef013d6e,
  0x2059eb8803d71, 0x1ad9eb9003d72, 0x1f59ebb803d77, 0x5f59ed9823d7d, 0x89f3ae3013d80,
  0xe023ae4013d82, 0x4459ec2003d84, 0xedbbae1813d89, 0xed4bae2813d8b, 0xae0bb09833d8d,
  0x4259ec7003d8e, 0x4359ec7803d8f, 0xec4baeb813d93, 0x3791ed6823d99, 0x3759ed4823d9e,
  0x3559ecf803d9f, 0x3659ed4003da8, 0x3759ed4803da9, 0x3791ed6803dad, 0x5f59ed9803db3,
  0xe0c3aff013db6, 0x6059edc003db8, 0x5e59edd003dba, 0x1f59ebb823dc0, 0xaffbb03813dc6,
  0x541ee4003dc8, 0x2a59ee7003dce, 0x2b59ee9803dd3]

theorem mhnbFullAnchorBatch38_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch38 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch38_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch38) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch38_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
