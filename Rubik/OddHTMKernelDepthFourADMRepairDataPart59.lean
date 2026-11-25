module

public import Rubik.OddHTMKernelDepthFourADMColumnRepairs
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768
set_option maxHeartbeats 0

set_option Elab.async false

def depthFourADMRepairColumns59 : List ADMRepairColumn := [
  ⟨40182, 26360, #v[
    (0, 16, 0x305418202809c2d4110d), (0, 16, 0x304e46a60909c2d4110d), (0, 16, 0x304e46a6090a8904b52d),
    (0, 16, 0x340f00a0886a9a14c110), (0, 16, 0x30541825a86aa014910d), (0, 16, 0x304e46a08981e014910d),
    (0, 16, 0x440c1440898182482486), (0, 16, 0x304e46a08981e014352d), (0, 16, 0x3414d225a96a9a141130),
    (0, 16, 0x30541820296aa014352d), (0, 16, 0x304e46a08821c904b52d), (0, 16, 0x304e46a0882282d4110d)
  ]⟩,
  ⟨40182, 34381, #v[
    (0, 16, 0xa208098296a4304b524), (0, 16, 0x98880ae0b6ae090b510), (0, 16, 0x98880ae0b6ae0880530),
    (0, 16, 0x98880ae0b698280b510), (0, 16, 0xa209699a9225a149104), (0, 16, 0x98880ae0622c280b510),
    (0, 16, 0xa42922da9220304b524), (0, 16, 0xa2096ac280a08d41104), (0, 16, 0x9888098268188980530),
    (0, 16, 0x9889699a609a0880530), (0, 16, 0x9889699a609a090b510), (0, 16, 0x98880982b22c280b510)
  ]⟩,
  ⟨40197, 14101, #v[
    (0, 16, 0x311a80adab0a42b804cd), (0, 16, 0x311644c1243348b2416d), (0, 16, 0x310d04410d305a62416d),
    (0, 16, 0x311644110134026690cd), (0, 16, 0x310d044124585ab690cd), (0, 16, 0x310d04410d5c026690cd),
    (0, 16, 0x310d0485305b48b2416d), (0, 16, 0x310d0441243348b2416d), (0, 16, 0x310d048504585ab690cd),
    (0, 16, 0x311644c10d305ab690cd), (0, 16, 0x310d044124585a62416d), (0, 16, 0x310d04410d305ab690cd)
  ]⟩,
  ⟨40197, 18560, #v[
    (0, 16, 0x982d3b51021c262348d), (0, 16, 0x98903c0c469da823430), (0, 16, 0x98276ae013b4280c08d),
    (0, 16, 0x98903c16d09c2923430), (0, 16, 0x982a82da4534280c08d), (0, 16, 0x982d3b52181dab2348d),
    (0, 16, 0x98276982d506090c08d), (0, 16, 0x988a6ae045342923430), (0, 16, 0x9890535702282923430),
    (0, 16, 0x988782da13b42923430), (0, 16, 0x9a043916d2288b0c090), (0, 16, 0x982d5410d0a8262348d)
  ]⟩
]

theorem depthFourADMRepairColumns59_checked : depthFourADMRepairColumns59.all ADMRepairColumn.check = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
