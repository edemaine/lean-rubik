module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part11 : List SubgroupSolutionColumn := [
  ⟨⟨53, 8409, #v[
    (14, 0x1aa82427585a469130), (13, 0xd541104b49024110), (14, 0x14d0c0290a08d390d0),
    (14, 0x1aa81d64485a469130), (13, 0xd54110405a469130), (14, 0x14d0c0288248d390d0),
    (14, 0xf0234886a2043c170), (13, 0xd541214349024110), (14, 0x1a82352d0a0300a1ab),
    (14, 0x14d0c0290a6043c170), (14, 0xf0234886a430510d0), (13, 0xd3b524485a469130)
  ]⟩, 0x9d07a9cfca88⟩,
  ⟨⟨53, 13231, #v[
    (14, 0x29091613408d0ada6), (14, 0x286c0c13408d0988b), (12, 0x6a42d0c10169824),
    (14, 0xc92202d0c10169824), (13, 0xd329a46850d22c24), (14, 0x2909161591a1819a6),
    (14, 0x29091613408d0988b), (14, 0x304360909a0b24110), (12, 0x6a2018112169824),
    (13, 0xd440302194d22c24), (12, 0x6a42d0c12d22c24), (14, 0x30436088188624110)
  ]⟩, 0xdd912acfca88⟩,
  ⟨⟨53, 13669, #v[
    (14, 0x8d3048d436066ada6), (14, 0x8d3048d4848b6988b), (14, 0x2a6a60882a01684c4),
    (14, 0x27820280a82d23564), (13, 0x10306043b52d4c090), (14, 0x9030521411ab0ac30),
    (14, 0x8d3048d436066988b), (14, 0x2a6a6090a82d23564), (14, 0x2a6a08821c2d23564),
    (14, 0x27825a869e01684c4), (13, 0x10306045410444090), (13, 0x105c08d5110d4c090)
  ]⟩, 0x8ce1eacfca88⟩,
  ⟨⟨53, 28081, #v[
    (12, 0x6860a2242680530), (12, 0x686070a48b0b510), (12, 0x690e4312062182d),
    (13, 0x781e0b2412123486), (13, 0xa0c130505a133530), (13, 0xa6aa068050123486),
    (13, 0xa235446ac2623504), (12, 0x691415c02682c2d), (12, 0x69141305ab82c2d),
    (12, 0x686070a1ab80530), (13, 0x1404880a5a624121), (12, 0x686070a1a60b510)
  ]⟩, 0xdcc685cfca88⟩,
  ⟨⟨53, 33903, #v[
    (14, 0x8d81c305b4d03c0c1), (13, 0xd090f0441046c110), (13, 0xd0914d4352d09130),
    (14, 0x8d81c305b56450561), (14, 0x1a121e07591246c110), (14, 0xc1241014849034170),
    (14, 0xc12412d40490590d0), (14, 0x8d8288d3056d540c1), (14, 0xc1225a80920b219b0),
    (13, 0xd0914d491246c110), (14, 0x8d586060c08d22c24), (13, 0xd0914d4910d09130)
  ]⟩, 0x7e1a86cfca88⟩,
  ⟨⟨53, 36711, #v[
    (12, 0x24124384c44b430), (13, 0x4685104350d5b428), (12, 0x240d03354d33430),
    (13, 0x454150435244b430), (12, 0x240d0584e45b430), (13, 0x4541504913043430),
    (13, 0x43b4f04913043430), (13, 0x4685214c12133428), (12, 0x2410d535644b430),
    (13, 0x43b4f0491044b430), (12, 0x391a8099a18052d), (12, 0x241645c0ed33430)
  ]⟩, 0xae6217cfca88⟩,
  ⟨⟨53, 38480, #v[
    (13, 0xb6ae044910481da6), (13, 0xb698304110481da6), (12, 0x8260168504811a6),
    (13, 0x6219a14852d2288b), (13, 0x622c304110481da6), (13, 0x6219a1485016a9a6),
    (14, 0x3043606234290ada6), (13, 0x10411a16994d0b48b), (12, 0x82601685300c08b),
    (13, 0xb6ae044913009c8b), (12, 0x8208d0b521805a6), (13, 0xb6ae044350d2288b)
  ]⟩, 0x99d2fcfca88⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part11_checked :
    depthFiveADMHPSubgroupColumns14Part11.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part11_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part11 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part11_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
