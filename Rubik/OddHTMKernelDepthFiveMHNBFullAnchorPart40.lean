module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch40 : List Nat := [
  0x6cc9fb7003f6e, 0x6fab2ea013f72, 0xc08b2ea813f73, 0x4aa1fbe803f7d, 0xbd7b5e4833f7e,
  0xc7ba288823f83, 0xb48b312813f85, 0xb38b313813f87, 0xeea9fc4803f89, 0xbd8b316813f8d,
  0x58a1fc8003f90, 0x6c41fca803f95, 0x89c9fcb003f96, 0xd819fcb803f97, 0xb68b305013f9d,
  0xc6d1fd0003fa0, 0xe791fd1003fa2, 0xe77227e023fa5, 0x65432de013fa8, 0x82b2dc013fac,
  0xec79fd8803fb1, 0xd249fd9803fb3, 0xa58b2e4013fb4, 0xdbd22ad823fb6, 0xb279fdb803fb7,
  0x5229fdd003fba, 0xeb79fde003fbc, 0x6a41fe2003fc4, 0x863364b033fc5, 0x91c9fe3003fc6,
  0xea3b3ad013fc9, 0x869a220823fcd, 0x2d49fe7003fce, 0x3319fe9803fd3, 0xc339fea803fd5,
  0xdf2339f813fd8, 0x5249fed003fda, 0xa5ea204023fdc, 0xdb9339d813fe2, 0xb239ff1803fe3,
  0xbf3b3a7813fe4, 0xd229ff3803fe7, 0xeb39ff6003fec, 0xec39ff7803fef, 0x5831ff8003ff0,
  0x28a3392813ff2, 0x127b393013ff7, 0x2931ffc003ff8, 0xc63a000004000, 0x5fab62f034001,
  0xe73a001004002, 0x5c8b398814004, 0x558b397814006, 0xbdb3659834009, 0x753200700400e,
  0x7f32008004010, 0xcd3b3ca814013, 0xe3233c4814019, 0x1e1a00d00401a, 0xa47b3c701401e,
  0x52c2011004022, 0x29a2011804023, 0xb42b3ba81402a, 0xae7a01580402b, 0xb51b3bf01402e,
  0xae3a01780402f, 0x529a019004032, 0x29e2019804033, 0x2dc201e80403d, 0x62cb2bc014040,
  0x629a022804045, 0x82cb2bf014046, 0x829a02580404b, 0x822a02700404e, 0x58e2028004050,
  0xe7d2029004052, 0xc9ab2b1814055, 0x89aa02b004056, 0xd84202b804057, 0x6c1a02e80405d,
  0xc692030004060, 0xe7332b6014065, 0x8942034804069, 0x1a8b2a181406b, 0x1c8b2a201406c,
  0xecd2038804071, 0xae92039804073, 0x5f0b5ed034079, 0x101a040004080, 0xd29a04580408b,
  0xd2c204780408f, 0x2cc204e80409d, 0xe49a2fd82409e, 0x9f1a04f80409f, 0x862a2fb0240a1,
  0x2c2a0510040a2, 0xc91b2d78140a6, 0xd3722f98240a8, 0x7fe20558040ab, 0xa07b2d40140ad,
  0x45437090140b3, 0x143a05d0040ba, 0x7abb70f8140be, 0x211a0618040c3, 0x5ca0640040c8,
  0x2aea0648040c9, 0x96bb6e68140cf, 0x983b6e58140d0, 0x26ea06c0040d8, 0x71bb6ea0140d9,
  0x57cb6e80140dc, 0xf3a06f0040de, 0x27325210240e0, 0xe7ca5208240e3, 0x24ea0728040e5,
  0x113a0750040ea, 0xe0b6e18140eb, 0xdeb6e00140ec, 0x2eea0768040ed, 0x29ea0778040ef,
  0x27ea07a0040f4, 0x23ea07b8040f7, 0x21a07c0040f8, 0xd7938d18340fc, 0x7b3b704014100,
  0x30ea080804101, 0x714b702014103, 0x2bea083804107]

theorem mhnbFullAnchorBatch40_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch40 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch40_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch40) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch40_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
