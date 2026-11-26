module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch53 : List Nat := [
  0xd7529d6815382, 0x909a9c4005388, 0xe5529c680538d, 0x909a9c401538f, 0x8db29c8005390,
  0x8de29ca805395, 0xd53a9cc005398, 0xd53a9cc01539c, 0xe53a9cf00539e, 0x9e529d20053a4,
  0x9fa29d28053a5, 0x59329d30053a6, 0xb7929d48053a9, 0xd7529d68053ad, 0x5b8a9c00153b5,
  0x67329dc0053b8, 0xa5b18200353b9, 0x4db29e00053c0, 0xaba29e18053c3, 0xc82a9e38053c7,
  0xe6529e48053c9, 0xe5a29e60053cc, 0xd33a9e70053ce, 0xa5b18200253d4, 0x67329dc0153d5,
  0xa27a9eb0053d6, 0xe6529e48153d9, 0x87e29ee8053dd, 0xd33a9e70153de, 0x23e29f18053e3,
  0xa83a9f28053e5, 0x458a9f48053e9, 0x15ca8e30153ee, 0x5f799190253f0, 0xbba28e58153f3,
  0x438a9fb8053f7, 0xc5528e88153f9, 0xe7a28ea0153fc, 0x5d8a9fe8053fd, 0x5f8a9ff0053fe,
  0x86c9887035402, 0xea52a01805403, 0xdfaaa03805407, 0x8d72a0500540a, 0x334a8db01540c,
  0xc3528dc815410, 0x8661938825412, 0xaf4aa0b805417, 0xa1d2a0d80541b, 0xa4d2a0e80541d,
  0x8972a0f00541e, 0x1d8a8cd015422, 0x7cf192f025423, 0x6b28ce015424, 0xcf52a12805425,
  0x1f8a8cf815427, 0x1e8a8d281542d, 0xdea2a1780542f, 0xa0528ee815434, 0xd36194b025435,
  0xc92a8f3815437, 0xe4a9949825439, 0x9a9aa1e80543d, 0xe0a2a1f00543e, 0xc0a2a20005440,
  0x8b1aa21005442, 0xe052a22005444, 0xa0a2a2500544a, 0x931a8f801544c, 0xbd42a28805451,
  0xbaa2a29805453, 0x741aa2a005454, 0xa0fa8ff015457, 0x7ee2a2d00545a, 0xbc4aa2f80545f,
  0x93ad32015460, 0xaa11a00835461, 0x233ad3a815468, 0x2f3aa3580546b, 0x706aa3780546f,
  0x6aeaa3a005474, 0xd3aa3b005476, 0x4e6aa3d80547b, 0xdf2a3e00547c, 0x4c6aa3f80547f,
  0x4d6aa40805481, 0x516ad14015486, 0x506ad12815488, 0x2cb19f003548a, 0x251aa4580548b,
  0x86b19ef03548c, 0x188ad02815491, 0x138ad01815492, 0x75eaa49805493, 0xcf2a4d00549a,
  0x13ead0981549b, 0x7feaa4f80549f, 0x18ead068154a1, 0xbf2a510054a2, 0x71b2a570054ae,
  0x6e62a5a8054b5, 0x5f4aa5b0054b6, 0x283aa5d8054bb, 0x2b3ad298154bd, 0x7beaa5f0054be,
  0x73eaa618054c3, 0xef2a630054c6, 0x796ad1c8154c9, 0x213aa660054cc, 0x76617288254cd,
  0x293ad228154d5, 0x80eaa6b8054d7, 0xa4a2e5d8154da, 0xaa416cc8254df, 0x2ecaa700054e0,
  0x76aaa710054e2, 0xa7a2e640154e4, 0x3a1aa750054ea, 0x4eaaa770054ee, 0xa70aa778054ef,
  0x7562a788054f1, 0x1e4aa790054f2, 0xa412e418154f5, 0xbde1aa78354f6, 0x7f62a7e8054fd,
  0xcd52e408154ff, 0xe352e3c815505, 0x112aa8700550e]

theorem mhnbFullAnchorBatch53_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch53 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch53_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch53) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch53_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
