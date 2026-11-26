module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part111 : List SubgroupSolutionColumn := [
  ⟨⟨1381, 28136, #v[
    (14, 0x888112d3856d410c4), (14, 0x888112d384c444164), (14, 0x88810d03850d4c164),
    (14, 0x88810d03850d410c4), (14, 0x888112d3856d4c164), (14, 0x88810d03852444164),
    (14, 0x890c0c154101490c4), (14, 0x88810d051121490c4), (14, 0x890c10d510c1490c4),
    (14, 0x888112d510c1490c4), (14, 0x88811013c0cd410c4), (14, 0x88811013c161490c4)
  ]⟩, 0xf3328585ebd0⟩,
  ⟨⟨1381, 35687, #v[
    (13, 0x4405245c1302248a), (14, 0x8651121311246a027), (13, 0x44b530335018208a),
    (13, 0x44050d591246a027), (13, 0x44050d341302248a), (13, 0x440524305218208a),
    (13, 0x44050d341046a027), (13, 0x440524305102248a), (13, 0x44b5303352d0a427),
    (14, 0x875c12d341046a027), (13, 0x44b5045c1302248a), (14, 0x880a48b81d6d0a427)
  ]⟩, 0xc9894f85ebd0⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part111_checked :
    depthFiveADMHPSubgroupColumns14Part111.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part111_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part111 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part111_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
