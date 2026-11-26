module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch48 : List Nat := [
  0xe0725da804bb5, 0xed1a5df004bbe, 0xec1a5df804bbf, 0x42c25e1004bc2, 0x3ca3961014bc4,
  0xbc9a5e4804bc9, 0xce9a5e5804bcb, 0xb4c25e7004bce, 0xc8c25e7804bcf, 0x569a5e9004bd2,
  0xbeb3968014bd3, 0x171a5ec004bd8, 0x7c43956014bda, 0x6dc25ee004bdc, 0xa11a5ef804bdf,
  0x6dab79a034be1, 0x7c9a5f2004be4, 0x7c2a192024be7, 0xb40b95d814be8, 0x5ae25f5804beb,
  0xb50b959014bec, 0x7ccb79e034bef, 0xa1a5f8804bf1, 0x6725fa004bf4, 0xe742697024bf6,
  0x39db154814bf9, 0x7c131dc034bfb, 0x1e6a600804c01, 0xaba604004c08, 0x4513147814c09,
  0x153a607004c0e, 0x38ea609804c13, 0x7dbb14a814c17, 0x46ea60c804c19, 0x373a60e804c1d,
  0x28b139814c23, 0x313a612804c25, 0x4bea614004c28, 0x56ea616804c2d, 0x333a617004c2e,
  0x80b141814c33, 0x58b143014c36, 0x3cea61f804c3f, 0x51ea624004c48, 0x2f316a014c50,
  0x1af31e2034c51, 0x7e3b172814c58, 0x11f262d004c5a, 0x7d3b171814c5b, 0x406262e004c5c,
  0x32ea62f804c5f, 0x2c131e8834c62, 0x86131e6834c64, 0xee7a6a7824c66, 0x4dea633804c67,
  0x6c2634004c68, 0x8a13234834c71, 0x2e2a639004c72, 0x83cb20b014c76, 0x516263d804c7b,
  0x82db20e014c7c, 0x41f31fd014c84, 0xb962642804c85, 0xbb42644004c88, 0x6ddb1f9814c89,
  0x43131ff814c8d, 0x44ab201014c96, 0x7cdb201814c97, 0x4b4264d004c9a, 0x78a264e804c9d,
  0x27a2701024c9e, 0xe54a64f804c9f, 0x65db1f2814ca5, 0xac92654004ca8, 0x562a655004caa,
  0x5f13211814cb1, 0x71db210814cb3, 0x5cc265a804cb5, 0xc59a65c004cb8, 0xad6265d004cba,
  0x379a65e804cbd, 0x5fdb242834cc1, 0x7adb21b814cc6, 0xe7f26f2024cc7, 0x5f4321d814cca,
  0x71a321c814ccd, 0x6e73227014cce, 0x326266a804cd5, 0xeeda66c804cd9, 0x2813221014cda,
  0xe942673804ce7, 0x51db1d0014cf0, 0xb9ea67d804cfb, 0x7a131c1814cfd, 0x58cb1bd014d00,
  0x44731be014d02, 0x1ee2682004d04, 0x4662682804d05, 0x5c72687004d0e, 0x28b139834d11,
  0x1cf31b2014d14, 0x57b1b3014d16, 0xbfd268c804d19, 0x8fb1b6014d1c, 0xbf72692804d25,
  0xecaa693804d27, 0xa1a5f8824d29, 0x82131d6814d2c, 0xe742697004d2e, 0xda42698804d31,
  0x7c131dc014d33, 0x1e6a600824d39, 0x1af31e2014d40, 0x2f316a034d41, 0xb9426a4004d48,
  0x89931ea014d49, 0xba726a5804d4b, 0x2c131e8814d4d, 0x8c5b1e7814d4e, 0xee7a6a7804d4f,
  0x86131e6814d51, 0x4d626a9804d53, 0x2a731e3014d56, 0x22b18c014d58, 0x97426ae804d5d,
  0x28db191014d62, 0xbb626b1804d63, 0xd7ba6d7024d64]

theorem mhnbFullAnchorBatch48_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch48 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch48_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch48) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch48_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
