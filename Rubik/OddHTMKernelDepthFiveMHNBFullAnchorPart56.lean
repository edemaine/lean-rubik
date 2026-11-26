module

public import Rubik.OddHTMKernelDepthFiveMHNBFullAnchorRows

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFullAnchorBatch56 : List Nat := [
  0x717acc6015866, 0x7c89beb035867, 0xbd52cf2815869, 0x55e2cee815870, 0xc791c1e835873,
  0xb382c3b805877, 0xbd82c3c805879, 0xba82c3e80587d, 0xb482c3f00587e, 0xad52c41805883,
  0x80e2cd9815885, 0x922ac43005886, 0x7de2cd001588a, 0xcc82cd781588c, 0x801ac4680588d,
  0xc779be2825895, 0x8e72cd5015896, 0x1232c4d00589a, 0x71aac4e00589c, 0x92fac4f80589f,
  0x38cabf00158a1, 0x7921b0d8358a3, 0x8e8ac538058a7, 0x6bf9b710258a8, 0x487ac550058aa,
  0x947ac558058ab, 0xca82c5a8058b5, 0xf2ac5b0058b6, 0xca52c0c0158bd, 0xd282c628058c5,
  0xa24ac648058c9, 0x72aac660058cc, 0x9b31b790258ce, 0xb7cac688058d1, 0x3db2c6a0058d4,
  0xc852c6c8058d9, 0xb8aac6f8058df, 0x8a4ac700058e0, 0x551ac018158e3, 0xba52c008158e6,
  0xb452c750058ea, 0xb352c758058eb, 0x9b49b870258ec, 0xdbcac768058ed, 0xdb32c798058f3,
  0xdfbac7a0058f4, 0xf1b9b8d0258f5, 0xe661b8e8258f7, 0x2ff2be20158fe, 0x7c21b9c825901,
  0xcc52be8815907, 0x94aac8500590a, 0xdd7ac8680590d, 0xd7f2ca9815911, 0x727ac89805913,
  0x4c7ac8d00591a, 0x3b2c8e00591c, 0x4d7ac90805921, 0xa531ad8035926, 0x8d7ac93805927,
  0x72e2c94805929, 0x3d4ac9500592a, 0x4cb2c9700592e, 0xa599ae1025933, 0xab52c9c805939,
  0x501ac9d00593a, 0xc882c9e80593d, 0xa531ad8025944, 0xd452ca2805945, 0x4c7ac8d015946,
  0x3b2c8e01594d, 0x3032ca700594e, 0xd7f2ca9805953, 0xb732caa805955, 0x354acad00595a,
  0x351acb500596a, 0xa2b2cb9005972, 0x501ac9d015974, 0xb87acbc805979, 0xb8b2cbd80597b,
  0xab52c9c81597f, 0x22e2cc1005982, 0xa599ae1035987, 0x717acc600598c, 0x7c89beb02598d,
  0x6d89be9025990, 0x3832c2c015991, 0x7d1acca005994, 0x2ef2c2a01599e, 0xad82c2a81599f,
  0x7de2cd00059a0, 0x922ac430159a4, 0xc779be28359a9, 0x8e72cd50059aa, 0xd052cd70059ae,
  0xcc82cd78059af, 0x80e2cd98059b3, 0xad52c418159b4, 0xdc82cdc8059b9, 0x300ac148159c0,
  0xddaace18059c3, 0x2f0ac180159c7, 0xd252ce48059c9, 0x2e0ac118159cd, 0x30f2ce70059ce,
  0xba82c3e8159d1, 0xb482c3f0159d5, 0xbd82c3c8159d6, 0xb382c3b8159db, 0x55e2cee8059dd,
  0xc791c1e8259df, 0xbd52cf28059e5, 0x4daac270159e8, 0xd482cf58059eb, 0x8daacf90059f2,
  0x9b99bb48359f3, 0x721acfa0059f4, 0xd70acfe0059fc, 0xb84acff8059ff, 0x75eaa49815a02,
  0x138ad01805a03, 0x188ad02805a05, 0xbf2a51015a0a, 0x18ead06805a0d, 0x7feaa4f815a0e,
  0xcf2a4d015a12, 0x13ead09805a13, 0x4d6aa40815a1a]

theorem mhnbFullAnchorBatch56_checked : checkMHNBFullAnchorBatch mhnbFullAnchorBatch56 = true := by
  decide +kernel

theorem mhnbFullAnchorBatch56_sound (m : Fin 2) {corner : Fin 40320}
    (member : corner ∈ mhnbFullAnchorBatchCorners mhnbFullAnchorBatch56) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner physicalBits :=
  mhnbFullAnchorBatch_sound m mhnbFullAnchorBatch56_checked member

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
