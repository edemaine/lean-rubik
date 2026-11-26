module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part76 : List SubgroupSolutionColumn := [
  ⟨⟨5200, 4412, #v[
    (14, 0xc13b50d3120a81886), (14, 0xc13b50d5b4870ac86), (14, 0xc13b5243402a0ac86),
    (14, 0xc13b50d5b48709a0b), (14, 0xc13b50d312076ae0b), (14, 0xc1541105c02a0ac86),
    (14, 0xc13b5243402a09a0b), (14, 0xc154110305aa6ae0b), (14, 0x10d30524434c481a0b),
    (14, 0xc154121334870ac86), (14, 0x10d30524434c482c86), (14, 0xc154110305a781886)
  ]⟩, 0x959cb8abe8c1⟩,
  ⟨⟨5201, 15348, #v[
    (13, 0x43c12d5920622030), (14, 0x86591213120b6a430), (14, 0x884850d5920622030),
    (14, 0x8781d70334866a430), (14, 0x8a699413120b6a430), (13, 0x43c1013120622030),
    (13, 0x43c1015b4866a430), (13, 0x43c1013120b6a430), (13, 0x453530334866a430),
    (14, 0x8a6a0885120b6a430), (14, 0x8a6a0874b4866a430), (13, 0x4535045c02b22030)
  ]⟩, 0x52ee0b57e8c1⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part76_checked :
    depthFiveMHNGSubgroupColumns14Part76.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part76_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part76 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part76_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
