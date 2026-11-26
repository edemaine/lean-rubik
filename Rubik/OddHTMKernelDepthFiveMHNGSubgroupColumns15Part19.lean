module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns15Part19 : List SubgroupSolutionColumn := [
  ⟨⟨3044, 8572, #v[
    (14, 0x866854133564699a9), (14, 0x8b0c0ed5b4d022da9), (14, 0x86684e45917021888),
    (14, 0x8b0c0ed5b4d021888), (14, 0x86684e43416182c88), (14, 0x8b0c0ed3117021888),
    (14, 0x8668541334d021888), (15, 0x10cd09c88534d022da9), (15, 0x10cd09c8682c30429a9),
    (14, 0x8b0c0ed310c182c88), (14, 0x8668541584c4699a9), (14, 0x86684e4590c182c88)
  ]⟩, 0x7941e94778e8⟩,
  ⟨⟨3404, 21604, #v[
    (15, 0x18866ac8b0a42d411a9), (14, 0x206829a16ac262208b), (14, 0x206829a1699ab2208b),
    (14, 0x20681e0481a0b0a5a6), (14, 0x20681e0481a066a1a6), (15, 0x188669a0b6a02d4c088),
    (14, 0x20b21c8d218860a5a6), (14, 0x20681e0482c860a5a6), (15, 0x188b0988b0a42d4c088),
    (15, 0x2dab819a60a42d4c088), (14, 0x20681e0481a066a48b), (14, 0x20b22830098262208b)
  ]⟩, 0xbb829c6579a8⟩,
  ⟨⟨3476, 31973, #v[
    (15, 0x2030411a90a42d51130), (15, 0x19a78248d5c086225a1), (15, 0x2030411ab228290b570),
    (15, 0x19a78248d3060b225a1), (15, 0x2030411a8826013c110), (15, 0x24268182a0c030310cd),
    (15, 0x19aa6a2043342b821a1), (15, 0x2030411a6829a80b570), (15, 0x20304c08609c290b570),
    (15, 0x19a7821a134086225a1), (15, 0x20304c0880a42d51130), (15, 0x2030411a681e09804d0)
  ]⟩, 0x7ab1e853fa8⟩
]

private theorem depthFiveMHNGSubgroupColumns15Part19_checked :
    depthFiveMHNGSubgroupColumns15Part19.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns15Part19_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns15Part19 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns15Part19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
