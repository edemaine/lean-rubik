module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGSubgroupColumns15Part10 : List SubgroupSolutionColumn := [
  ⟨⟨1451, 6, #v[
    (15, 0x4cd434cd4060482026), (15, 0x4cd4356148604825ab), (15, 0x4cd434cd40604825ab),
    (15, 0x4cd485700ae0922db0), (15, 0x4cd485700ae08699b0), (15, 0x6092412d410e46a60a),
    (15, 0x4cd434cd4b4300a1ab), (15, 0x54d44027225a881110), (15, 0x4cd440900a5a6221ab),
    (15, 0x4f04348a225a881110), (15, 0x4cd435614408d22426), (15, 0x19a8812014b4c443561)
  ]⟩, 0xfa5688d3d298⟩
]

private theorem depthFiveMHBNGSubgroupColumns15Part10_checked :
    depthFiveMHBNGSubgroupColumns15Part10.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHBNGSubgroupColumns15Part10_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHBNGSubgroupColumns15Part10 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHBNGSubgroupColumns15Part10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
