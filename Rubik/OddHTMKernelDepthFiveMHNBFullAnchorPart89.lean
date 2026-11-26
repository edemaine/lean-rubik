module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch89 : List Nat := [
  0x7c945ec028c8b, 0x81dc647808c8f, 0x76dc648008c90, 0x2f613aa018c98, 0x4a1464c808c99,
  0x29293a9018c9a, 0xac4650808ca1, 0x1c0c652008ca4, 0x1a0c652808ca5, 0xbe00c88018ca8,
  0xbf00c88818ca9, 0xc000c8b018cae, 0x1b0c659808cb3, 0x1d0c65b008cb6, 0x9d1c65c008cb8,
  0xf13465d808cbb, 0xe99c65f808cbf, 0x6d28c7a018cc2, 0xf124663008cc6, 0xbc00c80818cc8,
  0x6d1c9aa028ccb, 0xbd00c82818ccc, 0x240c6c018cd0, 0x1a40c6d018cd2, 0x2888c6d818cd3,
  0xf1a466c008cd8, 0xcf4c66d808cdb, 0xd7d49b9828cdc, 0xbb3466f808cdf, 0x2c88c74818ce1,
  0x8688f43038ce4, 0x972c673008ce6, 0xd74c673808ce7, 0x5ec0c91018ce8, 0x1544674808ce9,
  0xe7fc9c9028ced, 0xc100c97018cee, 0xc99c679808cf3, 0xcfc467b808cf7, 0xe72467e008cfc,
  0xc5d467e808cfd, 0x6244681808d03, 0x27c4682808d05, 0x912c683008d06, 0x3928ca5018d0a,
  0x6a9c686008d0c, 0x8b9c9c5028d0d, 0xa740ca0018d15, 0xf36c9c3028d17, 0xbc468c808d19,
  0x5440c25818d1a, 0x34a0c25018d1b, 0x957468f008d1e, 0x9ec468f808d1f, 0xa378c2a018d28,
  0xb600c2a818d29, 0x3a9c695008d2a, 0x762c697008d2e, 0xbe8c699808d33, 0xc14c69a808d35,
  0x947469b008d36, 0x17c8c00018d3a, 0x47e469e808d3d, 0x792c6a3008d46, 0xb300c05818d47,
  0x5a8bf4018d4c, 0x2a88bf4818d4d, 0x98746a7008d4e, 0xbf8c6a8808d51, 0x2688bfc018d54,
  0xb9946aa808d55, 0xb28c6ae808d5d, 0xb78c6af808d5f, 0x17446b0008d60, 0x5aa46b1808d63,
  0x7cc46b2008d64, 0xa1446b3808d67, 0x7ca8ed2038d69, 0x7c48c1e018d6b, 0x6d9c6b6008d6c,
  0xb500c21818d70, 0x7c1c992028d72, 0xb400c1d018d74, 0x6dc8ed6038d77, 0x39c8c0d018d7a,
  0x66c46be008d7c, 0xd944985828d81, 0x8a30ee8038d86, 0x399c6c5008d8a, 0x8a64980028d8b,
  0x588c6c8808d91, 0x5e8c6ca808d95, 0x48746cb008d96, 0xa1c8bd3818d9b, 0x1e30bd6018d9d,
  0x4a8c6cf808d9f, 0x378c6d0808da1, 0x5f30e2f038da4, 0x478c6d2808da5, 0xf17c6d5008daa,
  0x4f70beb018dac, 0xb2446d8808db1, 0xe44c6d9808db3, 0xb100bf0818db4, 0xee946db808db7,
  0x24746dd008dba, 0xb14c6df808dbf, 0xe7ac6e0808dc1, 0x2788bc2018dc2, 0x2988bbd818dc7,
  0x2388bbc818dc8, 0xf1ac6e6008dcc, 0xbe346e8008dd0, 0x1178bbf018dd1, 0x27746e9008dd2,
  0x23746eb008dd6, 0xb0d46eb808dd7, 0x89e46ec808dd9, 0xf0e46ee008ddc, 0xe0346ee808ddd,
  0xed446f0008de0, 0xec446f0808de1, 0xed946f3008de6, 0xae00be1818de7, 0xad00bdd818deb,
  0xadd0bde818dee, 0x8b6c946828df2, 0x56746fa008df4]

theorem mhnbFullAnchorBatch89_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch89 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch89_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch89) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch89_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
