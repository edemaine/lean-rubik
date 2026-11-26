module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGSubgroupColumns15Part0 : List SubgroupSolutionColumn := [
  ⟨⟨1, 1562, #v[
    (15, 0x4cd099a1305a16ac29), (15, 0x4cd099a1305a1699a8), (15, 0x5013342d099a133426),
    (15, 0x1a060a4276c10440607), (15, 0x4cd0ac303403009829), (15, 0x4cd099a15c03009829),
    (15, 0x1a0b819b0390c1411aa), (15, 0x52d311a46988d311ab), (15, 0x1a06098243c0cd48607),
    (15, 0x5015860182e04591ab), (15, 0x1a060a4276c130491aa), (15, 0x1a0609824534d0491aa)
  ]⟩, 0xf74458dec688⟩,
  ⟨⟨1, 20166, #v[
    (15, 0x5013060669887221b0), (15, 0x4e44342b6a48b2360b), (15, 0x4e4434262208b2360b),
    (15, 0x5216989033510411a7), (15, 0x5216ada430504491a7), (15, 0x5218202b0c130511a9),
    (15, 0x5013060b099a76a5b0), (15, 0x510099a45c124491a7), (15, 0x5216989058504491a7),
    (15, 0x5015c086099a76a5b0), (15, 0x4e44342b6a1ab68486), (15, 0x5013060921c8682db0)
  ]⟩, 0xf8568cdec688⟩
]

private theorem depthFiveMHBNGSubgroupColumns15Part0_checked :
    depthFiveMHBNGSubgroupColumns15Part0.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHBNGSubgroupColumns15Part0_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHBNGSubgroupColumns15Part0 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHBNGSubgroupColumns15Part0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
