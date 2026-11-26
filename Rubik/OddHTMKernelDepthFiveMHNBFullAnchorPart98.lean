module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch98 : List Nat := [
  0x94bcd66809acd, 0x1489e4019ace, 0x95389e5819ad1, 0x95b89e6819ad3, 0x44e4d6a009ad4,
  0x73b89eb819ad5, 0xe4d916e839adc, 0x88ecd6e809add, 0x2a189ed819adf, 0x5844d71009ae2,
  0x374d72009ae4, 0x9cecd74809ae9, 0x79f915d839aeb, 0x6a3cd76009aec, 0x79bcd77809aef,
  0x15f4d79009af2, 0x87ecd7b809af7, 0x7ec4d7d809afb, 0x7dc4d7e009afc, 0x2a98a02819b01,
  0x6e3cd85809b0b, 0x896cd86009b0c, 0x1bc4d89009b12, 0x474d8a009b14, 0x24c4d8a809b15,
  0x183cd8b009b16, 0x9168a12019b19, 0x419cd8e809b1d, 0xb3d118f839b1e, 0xaa74c96829b20,
  0x13f0a0d019b22, 0x3e44d95809b2b, 0x22c4d96809b2d, 0x9e0cd98009b30, 0x3e28aa9019b32,
  0x3e9cd9a809b35, 0x812cd9f009b3e, 0xe95cda1009b42, 0xca94da8009b50, 0x3ca8aa3019b52,
  0x128a8c019b58, 0x2a40a8d819b5b, 0x52f4daf009b5e, 0x382cdb1009b62, 0x73f8a91819b63,
  0x95f8a92819b65, 0x18b0a93019b66, 0xcd1cdb3809b67, 0x9578a95819b6b, 0xdf84db6009b6c,
  0xe484db6809b6d, 0x9b8919d839b6f, 0x121cdb8009b70, 0x55c4dba809b75, 0xa1d8ab4819b7d,
  0xcdc4dbf809b7f, 0x79411ba839b80, 0xd86cdc2009b84, 0xb36cc63829b85, 0x9220abe819b89,
  0x699cdca009b94, 0xdbb11ca839b96, 0xb3c4c5b829b99, 0x3428ac1019b9a, 0xa8c4dcf809b9f,
  0x1d74dd2009ba4, 0x977cdd2809ba5, 0x34c8a6c019ba8, 0xa100a6c819ba9, 0x3be4dd6009bac,
  0x7e1cdd6809bad, 0x34a8a73019bb6, 0xa158a73819bb7, 0x3d74dde009bbc, 0xb744de0809bc1,
  0x9b690ee839bc3, 0xe55cde3009bc6, 0xe65cde3809bc7, 0x871cde5809bcb, 0xd784de6009bcc,
  0x9360a50819bd1, 0xe75cde9009bd2, 0x1330a54019bd8, 0x7378a57819bdf, 0xbd94df0809be1,
  0xa690e9039be2, 0xb034df2809be5, 0x5474df3009be6, 0xa080a75819be9, 0x299104039bea,
  0xd734df6809bed, 0x3c48a7b019bee, 0xb874df9809bf3, 0x9a64dfa809bf5, 0xe884dfb809bf7,
  0x8be4dfd009bfa, 0xe084dfe009bfc, 0xbc74dfe809bfd, 0x1b74e00009c00, 0xc584e01809c03,
  0x4570a89019c0a, 0x92e0a89819c0b, 0x7639118039c0c, 0x8e39117839c0e, 0xc784e07809c0f,
  0x7939115839c13, 0xcf84e0a009c14, 0x67a8a2e019c1c, 0x9bfcca8029c1d, 0x9c0ce10809c21,
  0x9b0ce12809c25, 0x537ce13009c26, 0x967ce15809c2b, 0x8c7ce16809c2d, 0x22c8a24019c32,
  0xdd4ce1d809c3b, 0x3e48a27019c3c, 0xe85ce1f809c3f, 0x992ce21009c42, 0xdd84e23809c47,
  0x90a4e24009c48, 0x5944e25009c4a, 0x592ce2d009c5a, 0xd684e2e009c5c, 0x99a4e30809c61,
  0x9aa4e31809c63, 0xea5ce34009c68, 0x9fd8a40819c6a]

theorem mhnbFullAnchorBatch98_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch98 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch98_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch98) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch98_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
