module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part40 : List SubgroupSolutionColumn := [
  ⟨⟨1233, 6485, #v[
    (14, 0xe133427091214c086), (14, 0xe14b60a0b56d4860b), (14, 0xe140487691644060b),
    (14, 0xe1586076c1044060b), (14, 0xe13342a091244060b), (14, 0xe13342a0910d44086),
    (14, 0x1444b60a240c14c086), (14, 0xe14b60a0b56d44086), (14, 0xe14b60a0b4c44060b),
    (14, 0x1444b6070b56d44086), (14, 0xe14b607240c14c086), (14, 0x1444b6070b4c44060b)
  ]⟩, 0xd7c0997cd990⟩,
  ⟨⟨1233, 10927, #v[
    (14, 0x26690c4340ed22090), (14, 0xcd304c44348b6a889), (14, 0xcd304c44920981c26),
    (14, 0x2b0b561585416a490), (14, 0x26690c4590e16a490), (14, 0x2b0b5613354d22090),
    (14, 0xcd304c4434886a826), (14, 0x2b0b4cd5b54d22090), (14, 0xcd3056d4b48b6a889),
    (14, 0xcd304c443489229ab), (14, 0x266916d5b54d22090), (14, 0xcd304c449208229ab)
  ]⟩, 0xde52c27cd990⟩,
  ⟨⟨1234, 62, #v[
    (14, 0xc14412d804f059206), (14, 0xc14412d804f03402b), (14, 0xc144101241415c02b),
    (14, 0xc1440c13849041206), (14, 0xc144170536014402b), (14, 0xc1440c1384904c02b),
    (14, 0x1103410d384c169209), (14, 0xc14850d804f059206), (14, 0xc14850d804f03402b),
    (14, 0x110340c13b52d24028), (14, 0xc1484cd3b6014402b), (14, 0xc1485212354431206)
  ]⟩, 0xee6a8867d990⟩,
  ⟨⟨1234, 2560, #v[
    (14, 0x207819a8805216a609), (14, 0x150311303352d09104), (14, 0xed305015b52d09104),
    (14, 0xc44056182a0622c24), (14, 0xc4404cd0a82b22c24), (14, 0xed5c1215b5016c124),
    (14, 0xc44b4c469e0622c24), (14, 0x20a69a086910d22209), (14, 0xed305015b5016c124),
    (14, 0xed5c1213110d09104), (14, 0xc44056182a0b69824), (14, 0xc4404cd09c8669824)
  ]⟩, 0x4fe36067d990⟩,
  ⟨⟨1234, 30617, #v[
    (14, 0xc44402b6a8890920b), (14, 0xc4485a681c890920b), (14, 0xc44402b6a8886c086),
    (14, 0xc44402921e066c086), (14, 0xc4485a8229ab0920b), (14, 0xc44402622a080920b),
    (14, 0xc444029229ab0920b), (14, 0x16d4c02621da96c086), (14, 0xc44402621da96c086),
    (14, 0xc4440286a82b6c086), (14, 0x16d4120b09e080920b), (14, 0xc4440286a8260920b)
  ]⟩, 0x8b874e67d990⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part40_checked :
    depthFiveMHNGSubgroupColumns14Part40.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part40_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part40 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part40_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
