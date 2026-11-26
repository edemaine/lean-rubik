module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part78 : List SubgroupSolutionColumn := [
  ⟨⟨951, 1588, #v[
    (14, 0x2669e09240cd38501), (14, 0x2669e09241013b4c1), (14, 0x2669e086917050501),
    (14, 0x2669e08691213b4c1), (14, 0x290a0905111050501), (14, 0x2669e09241613c121),
    (14, 0x266a9a90b56454121), (14, 0x290a0903850d38501), (14, 0x2669e08690c13c121),
    (14, 0x2669e086911051161), (14, 0x266a9a90b504534c1), (14, 0x266a9a90b53051161)
  ]⟩, 0xbba858a66ed0⟩,
  ⟨⟨951, 39582, #v[
    (13, 0x1391103414d43524), (13, 0x1391215c14d43524), (13, 0x15050d334ed49104),
    (13, 0x139110591414b524), (13, 0x1391103414d49104), (14, 0x27224260a88981d64),
    (13, 0x150524311414b524), (14, 0x272194d5854441104), (13, 0x1391215c14d49104),
    (13, 0x139110590e441104), (13, 0x139121304e14b524), (14, 0x265b530590e441104)
  ]⟩, 0x665437a66ed0⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part78_checked :
    depthFiveADMHPSubgroupColumns14Part78.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part78_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part78 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part78_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
