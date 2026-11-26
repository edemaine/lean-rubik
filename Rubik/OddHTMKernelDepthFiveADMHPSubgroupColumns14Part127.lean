module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part127 : List SubgroupSolutionColumn := [
  ⟨⟨1847, 1381, #v[
    (12, 0x341704360481da6), (12, 0xa028825a481c28), (12, 0x341704849009c8b),
    (12, 0xa5a80a1a481c28), (12, 0x591644048d2288b), (13, 0x14b4eb8202d21e09),
    (12, 0xa0290a4900aa09), (13, 0x13ae082242d21e09), (12, 0x590d04849009c8b),
    (12, 0xa0290a1a481c28), (13, 0x1328886a6016a828), (12, 0xa0288202d21e09)
  ]⟩, 0x85ebd0c8f958⟩,
  ⟨⟨1847, 10058, #v[
    (12, 0x411243348a810cd), (13, 0x4822090988d81a01), (13, 0x16a08809a046c110),
    (13, 0x16a0896ae046c110), (12, 0x4c1043348a810cd), (12, 0x41124585a70c16d),
    (13, 0x16a0880ac8d09130), (13, 0x621c8b0a42d3c16d), (12, 0x4c104585a70c16d),
    (12, 0x4110d305a70c16d), (12, 0x4110d5c027810cd), (13, 0x822486690ed0a14d)
  ]⟩, 0x774439c8f958⟩,
  ⟨⟨1847, 15910, #v[
    (14, 0x87692080b50d5c029), (13, 0xd22dab0c16159204), (13, 0x14c03021a0122209),
    (14, 0xc1584d03116d09da9), (14, 0x87091702348622028), (14, 0x282408d311b032828),
    (13, 0x14c03022c8d82609), (14, 0x282408d3a60122428), (13, 0x1412046988d82609),
    (14, 0x26505a182e0122428), (14, 0x282408d311b0410ca), (14, 0xc1334c13416469c88)
  ]⟩, 0x1a7a53c8f958⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part127_checked :
    depthFiveADMHPSubgroupColumns14Part127.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part127_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part127 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part127_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
