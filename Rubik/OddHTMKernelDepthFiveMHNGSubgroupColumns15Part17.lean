module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns15Part17 : List SubgroupSolutionColumn := [
  ⟨⟨2372, 6430, #v[
    (15, 0x4d033524585a82282d), (15, 0x4d03350d305a82282d), (15, 0x1a09690d05350444024),
    (15, 0x1a068202b685046c0ed), (15, 0x4d03350d5c0292282d), (15, 0x4d0335243348909c2d),
    (15, 0x5643052d305a82282d), (15, 0x4d05852d305a82282d), (15, 0x1a080b504440f05c024),
    (15, 0x5643052d5c0292282d), (15, 0x1a066a890304cd4c024), (15, 0x564305015920809c2d)
  ]⟩, 0x7a0bd1357ce0⟩,
  ⟨⟨2762, 20017, #v[
    (15, 0x10c1411614c17021889), (15, 0x10c1410cd4417021889), (15, 0x10c14c0c44056181a08),
    (15, 0x10cd4c1644116469a09), (15, 0x10c14c16d440c181a08), (15, 0x10c1411614c0c182c89),
    (15, 0x10c141161410d021889), (15, 0x10c1410cd440c182c89), (15, 0x10c1410cd484cd0ae08),
    (15, 0x1161434cd434c469a09), (15, 0x10c14c0c4404cd0ae08), (15, 0x10c1410cd440c181a08)
  ]⟩, 0x42c3bb5717e0⟩,
  ⟨⟨2909, 23, #v[
    (15, 0x1a070a48681a076a086), (15, 0x1a070a1a6218870a486), (15, 0x1a070a1a80a82b81886),
    (15, 0x1a070a1a80a82609a0b), (15, 0x1a070a1a969e0681886), (15, 0x1a070a1a809c8b6ae0b),
    (15, 0x1a070a1a622daa6a086), (15, 0x1a070a4886a9ab0ac86), (15, 0x1a0a2220981dab09a0b),
    (15, 0x1a070a48681a076a60b), (15, 0x1a070a1a96a9a66ae0b), (15, 0x1a070a1a62188a2220b)
  ]⟩, 0xd67688c7b8a8⟩
]

private theorem depthFiveMHNGSubgroupColumns15Part17_checked :
    depthFiveMHNGSubgroupColumns15Part17.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns15Part17_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns15Part17 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns15Part17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
