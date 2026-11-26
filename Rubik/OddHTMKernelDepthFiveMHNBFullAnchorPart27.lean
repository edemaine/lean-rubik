module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch27 : List Nat := [
  0xa781547802a8f, 0xe19548802a91, 0x6141675812a92, 0x1fc1675012a93, 0xa94967f812a97,
  0xa681550002aa0, 0x619967a812aa1, 0x3b29551002aa2, 0xb3a2fbd832aa6, 0x19554002aa8,
  0x79e2ece822aa9, 0x5a415fd812aaa, 0x79f1607012aae, 0xca49605812ab3, 0xc25955e002abc,
  0xdba2f3f032ac3, 0x69a9562002ac4, 0x6ba95da012ac6, 0xa8c9564802ac9, 0x341aead822ad2,
  0xb3c95dc812ad5, 0x294156d802adb, 0x4a795d6812ae0, 0x1da95d5012ae2, 0x2f31572002ae4,
  0x76895d2812ae9, 0x7cfaf24032aea, 0x29a9577002aee, 0xa819577802aef, 0x694157a002af4,
  0x7d215f0012af5, 0xcd595f7812af6, 0xce595f8812af9, 0x2b9957e802afd, 0x2b4957f002afe,
  0x43b15f4012b03, 0xcc91582802b05, 0xdb52f2e832b06, 0x73215e4812b09, 0x7c32f43032b0a,
  0x2fe158a002b14, 0xcc7958e802b1d, 0xa9a95ef812b1f, 0x33715b1012b20, 0x7479591802b23,
  0x9b3ae85032b27, 0xfc95ab012b2a, 0x4b1596002b2c, 0x7789597802b2f, 0x2419599802b33,
  0x4b7959a002b34, 0x788959b802b37, 0x73e159c802b39, 0x4c715c3012b3c, 0xbb795ca012b40,
  0xabc95a0802b41, 0x77195a2802b45, 0x32495a3002b46, 0xcc595c7812b49, 0xad495c2812b4b,
  0x32a95a7002b4e, 0xa0c95a8802b51, 0x4b7959a012b52, 0xc4595aa802b55, 0xfc95ab002b56,
  0x9b3ae85022b5b, 0xc3595ae802b5d, 0x7789597812b60, 0x33715b1002b62, 0xb2315b2802b65,
  0xd0595bf012b6d, 0x49e15ba812b70, 0x49e15ba802b75, 0xd0595bf002b7e, 0x32a95a7012b80,
  0xad495c2802b85, 0x4c715c3002b86, 0x73e159c812b8b, 0x32495a3012b8d, 0xcc595c7802b8f,
  0x77195a2812b90, 0xbb795ca002b94, 0xabc95a0812b95, 0x294156d812b9a, 0x29a9577012b9e,
  0x81895cf802b9f, 0x7cfaf24022ba2, 0x76895d2802ba5, 0x2f31572012ba8, 0x1da95d5002baa,
  0x4a795d6802bad, 0xa8c9564812bb2, 0x6ba95da002bb4, 0x341aead832bb6, 0xb3c95dc802bb9,
  0x3da95e1002bc2, 0xdba2f3f022bc4, 0x73215e4802bc9, 0x7c32f43022bca, 0x2fe158a012bd4,
  0xcc7958e812bdd, 0xa9a95ef802bdf, 0x7d215f0002be0, 0x72215f0802be1, 0xdb52f2e822be7,
  0x43b15f4002be8, 0xcc91582812beb, 0xcd595f7802bef, 0xce595f8802bf1, 0xcf595fa002bf4,
  0x2b4957f012bf6, 0x5a415fd802bfb, 0x66215fe002bfc, 0x79e2ece832bfd, 0xcb59600802c01,
  0xca49605802c0b, 0x79f1607002c0e, 0x1bb1620012c11, 0x7f41622812c12, 0x18f960b002c16,
  0x507960b802c17, 0xae1962b812c1e, 0x7079610002c20, 0x7ff9610802c21, 0x1b19611002c22,
  0x1fb1626012c23, 0x7779612802c25, 0x6b7aeeb022c26]

theorem mhnbFullAnchorBatch27_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch27 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch27_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch27) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch27_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
