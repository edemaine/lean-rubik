module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part6 : List SubgroupSolutionColumn := [
  ⟨⟨41, 9065, #v[
    (13, 0x481829091a434124), (14, 0x30384892249033524), (14, 0x30504890a20131104),
    (13, 0xd3b52481827691a1), (14, 0x30384886a02d59104), (13, 0x482e080920158504),
    (14, 0x8809887235104408d), (14, 0x3050488826015b524), (14, 0x880988a0c1244c08d),
    (14, 0x90305212348b21944), (14, 0x90304ca6c0905c124), (13, 0xd541216988a691a1)
  ]⟩, 0x8f857177e888⟩,
  ⟨⟨41, 20863, #v[
    (13, 0x1040490334cd43604), (13, 0x103b50d2182a811a4), (14, 0x280c0c43b48d22206),
    (13, 0x10541216ac87811a4), (13, 0x1040490335614b604), (13, 0x104b48880561485b0),
    (14, 0x29684d0392048202b), (13, 0x104b488804cd405b0), (14, 0x280c0c43b48d2242b),
    (14, 0x280c16d512048202b), (14, 0x280c16d385a16a606), (13, 0x103b52482c2a811a4)
  ]⟩, 0xcc55cc77e888⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part6_checked :
    depthFiveADMHPSubgroupColumns14Part6.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part6_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part6 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part6_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
