module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part111 : List SubgroupSolutionColumn := [
  ⟨⟨17954, 5880, #v[
    (14, 0x266a88b69e013402a), (14, 0x8621dab69da15b42a), (14, 0x8622a0609c303342a),
    (14, 0x266a88b6a9a433487), (14, 0x8621da621c8d34087), (14, 0x26690e1304f05b487),
    (14, 0x8621dab6aa045c087), (14, 0x2669144434e44b487), (14, 0x2669c2b81da433487),
    (14, 0x26690e1440e14c02a), (14, 0x26690e13054d5c02a), (14, 0x2669c2b82a013402a)
  ]⟩, 0xfac0d1541de3⟩,
  ⟨⟨17954, 30867, #v[
    (14, 0x1a4310e46a5aa225aa), (14, 0x1a4310e46a027821aa), (14, 0x1a45b4ed0988782e07),
    (14, 0x1a4310e46a5a70a607), (14, 0x1a45b550218276adaa), (14, 0x1a4310e46ac8782e07),
    (14, 0x1a45b4ed0a20a0a607), (14, 0x1a45b4ed0a427821aa), (14, 0x1a4310e469a07099aa),
    (14, 0x1a45b550224876a207), (14, 0x1a45b4ed0adaa099aa), (14, 0x1a4310e469a0a21a07)
  ]⟩, 0xa839ce541de3⟩,
  ⟨⟨17954, 35176, #v[
    (14, 0x1a133427221a70ae07), (14, 0x1a13342722487699aa), (14, 0x1a1334e45c0ed0a207),
    (14, 0x1a133427221aa22daa), (14, 0x1a1335415b4f0221aa), (14, 0x1a14c0e4490e182607),
    (14, 0x1a133427218276a5aa), (14, 0x1a14c0e4434f0221aa), (14, 0x1a13342a0a20722daa),
    (14, 0x1a14c141440ed0a207), (14, 0x1a14c0e4491446a5aa), (14, 0x1a13342a0a20a0ae07)
  ]⟩, 0xb1067e541de3⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part111_checked :
    depthFiveMHNGSubgroupColumns14Part111.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part111_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part111 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part111_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
