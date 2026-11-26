module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part135 : List SubgroupSolutionColumn := [
  ⟨⟨1964, 14391, #v[
    (14, 0x280988d3411033487), (14, 0x280988d5913033487), (14, 0x296ac8d5913033487),
    (14, 0x280ada15b5245c02a), (14, 0x280988d341215b487), (14, 0x280ada1311045c02a),
    (14, 0x2969a045c1215b487), (14, 0x280ada13113033487), (14, 0x280988d591045c02a),
    (14, 0x2982c280ada15b42a), (14, 0x296ac8d591045c02a), (14, 0x2822e090ada15b42a)
  ]⟩, 0xae11f2357998⟩,
  ⟨⟨1964, 27678, #v[
    (14, 0x8921950334260b4d0), (13, 0x44910d591ab0b4d0), (13, 0x443501311a669170),
    (13, 0x443501311ab0b4d0), (13, 0x44352d591ab0b4d0), (14, 0x8869d70334260b4d0),
    (13, 0x44352d591a669170), (14, 0x89224860c0e90b4d0), (13, 0x44910d591a669170),
    (14, 0x886988880521825aa), (14, 0x88699445c08b69170), (14, 0xd0404ed820880a48d)
  ]⟩, 0xed0c65357998⟩,
  ⟨⟨1964, 32896, #v[
    (14, 0x1016a606098903b524), (14, 0x110391ab2411033570), (14, 0xc46ac90511615b570),
    (14, 0xc469a01540c4304d0), (14, 0x110391a6805015b570), (14, 0x1016a086819a451104),
    (14, 0x1016a08b2182d53524), (14, 0x110391ab24110584d0), (14, 0xc469a013b57033570),
    (14, 0xc469a013b4c15b570), (14, 0xc469a013b570584d0), (14, 0xc46ac9038564304d0)
  ]⟩, 0xa7a626357998⟩,
  ⟨⟨1964, 34962, #v[
    (14, 0x110541018182980570), (14, 0x1103b53021a09240d0), (14, 0x161591ab6ae0724110),
    (14, 0xcd5c08682daa24110), (14, 0xcd5c08b219aa24110), (14, 0xcd3060b8188769130),
    (14, 0xcd3060b82daa24110), (14, 0x161591ab6982a69130), (14, 0xcd306060ac8769130),
    (14, 0x1105412d0ac28240d0), (14, 0x1213911021a09240d0), (14, 0xcd3060609a0724110)
  ]⟩, 0x61197e357998⟩,
  ⟨⟨1964, 39156, #v[
    (14, 0x860c0f04110134130), (14, 0x860c0f04112d5c130), (14, 0x8b810e44912d5c130),
    (14, 0x13022e096a20781170), (14, 0x860c0f04112d30510), (14, 0x860c14d4050458510),
    (14, 0xc16ac3050609225a9), (14, 0x8b811414410d30510), (14, 0x860c0f04c12458510),
    (14, 0x860c14d4b52134130), (14, 0x8b811414410d5c130), (14, 0x860c0f04c10d5c130)
  ]⟩, 0xe9537357998⟩,
  ⟨⟨1965, 1654, #v[
    (13, 0x782da43110453530), (13, 0x782da45b4c43b4d0), (13, 0x782da45b50d39110),
    (13, 0x7818903411051110), (13, 0xa6982d334c43b4d0), (13, 0x7818905910453530),
    (13, 0x782da4310d039170), (13, 0x781890590d039170), (14, 0xcb219a45b50d39110),
    (13, 0x781890340c1534d0), (14, 0xcb22c2d3350d39110), (14, 0xcb22c2d334c43b4d0)
  ]⟩, 0xaa7c58a57998⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part135_checked :
    depthFiveADMHPSubgroupColumns14Part135.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part135_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part135 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part135_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
