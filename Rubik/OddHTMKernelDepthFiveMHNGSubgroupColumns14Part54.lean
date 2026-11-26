module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part54 : List SubgroupSolutionColumn := [
  ⟨⟨2066, 11054, #v[
    (14, 0x101311a721a060a606), (14, 0x101311aa099ab6a206), (14, 0x1015b4276988b2202b),
    (14, 0x101311aa0ac266a42b), (14, 0x101311aa099ab6a42b), (14, 0x1015b4276adab6a206),
    (14, 0x1015b4276ada62202b), (14, 0x101311a722c8b2202b), (14, 0x12d3408a6ada62202b),
    (14, 0x101311aa0ac266a206), (14, 0x101311aa099a62202b), (14, 0x1015b42a82e060a606)
  ]⟩, 0xf4e7025719d8⟩,
  ⟨⟨2066, 24221, #v[
    (14, 0x8881c8b09a043b4d0), (14, 0x86229a909a043b4d0), (14, 0x86229a88188d51170),
    (14, 0x8b6a828219a1534d0), (14, 0x890a9ab8188d51170), (14, 0x8621e0922c3039170),
    (14, 0x8621e09219a1534d0), (14, 0x8621e086983039170), (14, 0x888282b219a1534d0),
    (14, 0x86229a882da1534d0), (14, 0x8909e06219a1534d0), (14, 0x8881c8b0ac8d51170)
  ]⟩, 0x298f745719d8⟩,
  ⟨⟨2066, 24744, #v[
    (14, 0x2016c0ca6ae090ae07), (13, 0x100b6088188981a07), (13, 0x100b6090ac8981a07),
    (13, 0x100b60882da922daa), (14, 0x2a819a680570340f0), (14, 0x276ac860b4cd33550),
    (13, 0x100b60909a090ae07), (13, 0x100b6088188822daa), (14, 0x276ac860b5615c0f0),
    (14, 0x2769a0b0b5615c0f0), (14, 0x2016c0ca69829699aa), (13, 0x100b6090ac8822daa)
  ]⟩, 0x3ab43c5719d8⟩,
  ⟨⟨2066, 33625, #v[
    (14, 0x86690ed0a02d58530), (14, 0x8b0b4e18220130530), (14, 0x880920a0ac8d3110d),
    (14, 0x86690ed0a5a45b510), (14, 0x86691502260130530), (14, 0x8609c248248d5b52d),
    (14, 0x86690ed0a02d33510), (14, 0x860a8246a2045910d), (14, 0x8609c24821a13352d),
    (14, 0x8b0b5446a1a45b510), (14, 0x896c0278188d5b52d), (14, 0x8609c248248d3110d)
  ]⟩, 0x5cb82e5719d8⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part54_checked :
    depthFiveMHNGSubgroupColumns14Part54.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part54_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part54 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part54_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
