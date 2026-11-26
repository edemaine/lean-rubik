module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch94 : List Nat := [
  0xd83ca32009464, 0x8a1ca34009468, 0xba38f2e819469, 0xb43ca3580946b, 0xdb9ca38009470,
  0x5548f2b019472, 0x9b1c788829474, 0xdb64a3b009476, 0xb33ca3b809477, 0xf1d4789029479,
  0xdfd4a3e00947c, 0xe63479082947f, 0xafd8f17819481, 0xbcd8f16819482, 0xa2bca43009486,
  0xb5d8f0e819487, 0xbef4a48009490, 0xbff4a48809491, 0x3ce4a49009492, 0xe83ca4a809495,
  0x7d0ca4c809499, 0xae30eaa81949b, 0x7174a4f00949e, 0x7c0ca500094a0, 0x5a7ca508094a1,
  0x348c7438294a2, 0x1f30ea60194a5, 0x7b0ca530094a6, 0x4330ea70194a9, 0x7e0ca558094ab,
  0xadc8ea18194ad, 0x7a70ebd0194b0, 0x6be476a0294b1, 0x8e98ec18194b7, 0xc9d8ec20194b8,
  0xb348ec38194bb, 0xc734a608094c1, 0xc534a620094c4, 0x63f4a630094c6, 0xf03ca650094ca,
  0x7f78e928194cb, 0x6c74a690094d2, 0xe84ca698094d3, 0x8308e8e8194d4, 0xa994a6b8094d7,
  0x62f4a6d0094da, 0xbc94a6f8094df, 0xf06ca710094e2, 0xcbd8eb78194e4, 0xcb74a748094e9,
  0xe264a770094ee, 0x42e4a790094f2, 0x8864a798094f3, 0x7d74a7c0094f8, 0x2b18e9d8194fd,
  0x7274a7f0094fe, 0xdb3c7500294ff, 0xcd0ca81809503, 0x43e4a82809505, 0xccf8e9c819507,
  0xcf0ca8600950c, 0xce0ca8680950d, 0x174a88009510, 0x168ca89009512, 0x574a8a009514,
  0x4b38cca019519, 0x196ca8d80951b, 0xf8ca8f80951f, 0x186ca91809523, 0x78e8cc4819524,
  0x9b7cb07029527, 0x173ca9600952c, 0x99bca9680952d, 0x17f4a9700952e, 0x4a38cbe819531,
  0x3e3ca9a809535, 0x7cbca9c009538, 0x76e8cb681953b, 0x1dc8cb501953d, 0x3a3caa0809541,
  0x1b40cd9019542, 0x1ff0d52039543, 0x18b8cdb019546, 0x3d3caa3809547, 0x6b3caa4009548,
  0xae40d5483954a, 0x693caa8009550, 0x7fb8ce0819551, 0xb74aa9009552, 0x7738ce2819555,
  0x393caad80955b, 0x83c0ccd81955d, 0x8a3caaf00955e, 0x6d3cab0009560, 0x82e8cd6019562,
  0x3c3cab2809565, 0x456cab8809571, 0x12bcabb009576, 0x476cac0809581, 0x466cac2809585,
  0x3444ac580958b, 0xa2ecac780958f, 0xb3a8d73839590, 0xdbe4ad4029593, 0xa38cacc009598,
  0x9274acf00959e, 0x3444ac58295a4, 0x9974ad30095a6, 0xdbe4ad40095a8, 0xb3a8d738195ab,
  0x6bc8d6e0195af, 0xb7e4ada8095b5, 0x842cade0095bc, 0x8ea4ade8095bd, 0x8ea4ade8295c0,
  0x842cade0295c1, 0x8e2cae70295c5, 0x8e2cae70095ce, 0x34f4afd0295d1, 0x99c4ae90095d2,
  0x54a4ae98095d3, 0xc018d8b0195d7, 0xc900d8a0195da, 0xc700d858195dc, 0xdb6caef0095de,
  0xb6e4af00095e0, 0xa264af10095e2, 0x92c4af48095e9]

theorem mhnbFullAnchorBatch94_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch94 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch94_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch94) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch94_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
